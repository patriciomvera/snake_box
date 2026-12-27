import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 129755660517446) (lf 57349)) (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 9372081006510169096264) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 1157562556476244038) (lf 8389369947) (lf 8389369947))) (node (node (lf 221195) (lf 3391789) (lf 7748380193164053757978) (lf 221195)) (node (lf 3288703013) (lf 7896044218846057807900) (lf 3288703013) (lf 3288703013)) (node (lf 120410416439435) (lf 1157515273314795528) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 675614718278418440) (lf 2007269) (lf 2007269))) (node (node (lf 927828394321764490) (lf 3539313) (lf 909834884250943556) (lf 927828394321764490)) (node (lf 16443220149) (lf 8043708244528061857822) (lf 16443220149) (lf 16443220149)) (node (lf 7583965263) (lf 141296774529038) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 7453223273088327909388) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738707979) (lf 981902379597906006) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 7822347324439237607470) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 1157559254988521498) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 7305793436785970806798) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 135255768875116) (lf 11074084997)) (node (lf 125906229436549) (lf 9150666008041444212760) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 9372026965513663807564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 1157560358258262098) (lf 6376087639) (lf 6376087639))) (node (node (lf 42334217707533) (lf 3195205) (lf 7748380198661611896868) (lf 42334217707533)) (node (lf 1062952877965025420) (lf 8043744272225569259548) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344237589254090412032012) (lf 1098966828892192776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369576617) (lf 9224254817156718952456) (lf 15369576617) (lf 15369576617))) (node (node (lf 97316511015049) (lf 3309947) (lf 9076707920249398837318) (lf 97316511015049)) (node (lf 12819292311) (lf 9372080988917983051816) (lf 12819292311) (lf 12819292311)) (node (lf 16174948497) (lf 17248600134) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 7748524300655548481548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952629915) (lf 6346391609265000529936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 141298250924068) (lf 8120901657) (lf 8120901657)) (node (lf 1135045110511911098) (lf 8707809036785230168078) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 1122313) (lf 3490073) (lf 7748380190965030502422) (lf 1122313)) (node (lf 12215189671) (lf 8855148809891132719132) (lf 12215189671) (lf 12215189671)) (node (lf 40136939708425) (lf 9371927890719907987540) (lf 40136939708425) (lf 40136939708425)) (node (lf 14966972575) (lf 76974940848136) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093893) (lf 3342667) (lf 7453367402570055188518) (lf 112710479093893)) (node (lf 3288719405) (lf 9297933719155262193694) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 882794047046451212) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 78074720927756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044239291965446) (lf 954870333587488792) (lf 9076743951245441122378) (lf 10256777044239291965446)) (node (lf 3825541145) (lf 8043699245025388494892) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230532) (lf 747686058896179222) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982748852) (lf 9076897039547911536652) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8117414157133615939724) (lf 9371756716550672252944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905995) (lf 91270270533670) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067180221) (lf 135249997512726) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 9224263832052555104278) (lf 110511187435657)) (node (lf 12416524455) (lf 7527055294175667142684) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 82472499068936) (lf 1826977) (lf 1826977))) (node (node (lf 25840603750411) (lf 3440993) (lf 9224281855247157641254) (lf 25840603750411)) (node (lf 11879653521) (lf 7527109338470707314718) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330831) (lf 10805690382) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091565) (lf 135249326424076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232283) (lf 9372062976718496792620) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003847) (lf 1125988427595989014) (lf 65426781003847) (lf 65426781003847)) (node (lf 139654621749462) (lf 7453160223793056235534) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 105014032031887) (lf 9371900831738748370960) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 9371873833230728282170) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 1157559257807093828) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 111061815083046) (lf 1153061709118619870) (lf 1153061709118619870))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 137452242026566) (lf 1138821)) (node (lf 10773132750418941878276) (lf 9371729699350954491928) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11953868503918762827780) (lf 9371873843126332932172) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8389369933) (lf 111061479833674) (lf 8389369933) (lf 8389369933))) (node (node (lf 10403029131) (lf 3391797) (lf 882790196742488090) (lf 10403029131)) (node (lf 7315234829) (lf 9297996768450533867548) (lf 7315234829) (lf 7315234829)) (node (lf 8634058123378647646346) (lf 1157532865501102088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676933) (lf 738665113061720072) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3252619) (lf 9076743947946906239044) (lf 1187857)) (node (lf 1098981675520925860) (lf 8043744273325080887326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965257) (lf 1125988427059118094) (lf 7583965257) (lf 7583965257)) (node (lf 69826438094895) (lf 7231871351402665394188) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10404369013426501148682) (lf 6346364587667236257808) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 9298086850338686091310) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 747687708901818404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936633724986) (lf 9076680867865308987406) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 135256305746036) (lf 13221798021)) (node (lf 1026919682362613892) (lf 6198817663272125448220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172895966150788) (lf 8855392031758801862734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604055) (lf 1157560360003092588) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 9224119724561060380708) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 9371927859933582409756) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 1125988426656464904) (lf 130306155323595) (lf 130306155323595)) (node (lf 16711753897) (lf 891787500392595464) (lf 16711753897) (lf 16711753897))) (node (node (lf 114908697043081) (lf 3416479) (lf 9002956972751445442630) (lf 114908697043081)) (node (lf 16577388695) (lf 9297942734051098345516) (lf 16577388695) (lf 16577388695)) (node (lf 185823505580115) (lf 17248911468) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407239156768852) (lf 9076689873965052117004) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 33537051025421) (lf 8043492064049366286352) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 9298077846437966217268) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 1157562554194542628) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 9076861011850404134926) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 22541666230281) (lf 3277083) (lf 9224119716864478986262) (lf 22541666230281)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 9298140915524447191126) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778321) (lf 9076428662987640897544) (lf 778321) (lf 778321))) (node (node (lf 7526974222789667537028) (lf 3539277) (lf 9076680881059448520742) (lf 7526974222789667537028)) (node (lf 3288702993) (lf 7600842271570151194654) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 909815644810723340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1639378441600868428) (lf 7748272099076415275020) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 118209782210711) (lf 954870333855924252) (lf 1107996566927294538) (lf 118209782210711)) (node (lf 12416639145) (lf 9371864818334892130348) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 1157533965952270358) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 108861181181966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636696870935) (lf 8043618164838932889616) (lf 34636696870935) (lf 34636696870935)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626341195803) (lf 1157560355305472038) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 10335666202) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900803498022609028) (lf 3326245) (lf 945838392502534166) (lf 900803498022609028)) (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 141303082745889) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 108860778528776) (lf 1810593) (lf 1810593))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 9224317884044176670758) (lf 81605370723237347941498886)) (node (lf 12550856885) (lf 8043618172535514284062) (lf 12550856885) (lf 12550856885)) (node (lf 122609439695047) (lf 1157509776159227918) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307497500845) (lf 7305586270103599759372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161576584) (lf 927851487487967304) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107355) (lf 7600878309163263246382) (lf 12685107355) (lf 12685107355)) (node (lf 65426780905495) (lf 1157516374034399258) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 693632415322816526) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 9298275985030361579536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 9371909862027747311674) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 909835987185123398) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 134151559610406) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 134153975529546) (lf 1089541)) (node (lf 1315079681447600132) (lf 8043618169236979400728) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747322053) (lf 8855401037858544992332) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 1157560357721391178) (lf 14832853197) (lf 14832853197))) (node (node (lf 13624369291) (lf 3375425) (lf 1062934181837635610) (lf 13624369291)) (node (lf 130304007577765) (lf 7600977378459460927516) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 945844441561317384) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369543845) (lf 747672312316477448) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3449251) (lf 1098986069003452484) (lf 44531361898505)) (node (lf 11437512784544570728470) (lf 9371927861033094037534) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14027448521) (lf 17248239642) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 9076545758776975998988) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407060603019) (lf 5829873768000938803216) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107357) (lf 9298140893534214635566) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 891802896977936420) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 8707754993589701623822) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 6125057705276382412822) (lf 2617319431)) (node (lf 25841275035655) (lf 6715326497336932417564) (lf 25841275035655) (lf 25841275035655)) (node (lf 5839052807) (lf 9298140911126400680014) (lf 5839052807) (lf 5839052807)) (node (lf 14967070935) (lf 135250735710318) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3457353) (lf 909817292064899108) (lf 112711552835723)) (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 17248124940) (lf 112713566560397) (lf 112713566560397)) (node (lf 136354744303784) (lf 8707809033486695284744) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1237015) (lf 3539325) (lf 9076861042636729712710) (lf 1237015)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 119860996235458) (lf 16375881844) (lf 119860996235458) (lf 119860996235458)) (node (lf 139104933028053) (lf 8707809035685718540300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958042) (lf 7600833256674315042832) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 1157533967026012198) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 91269531746326) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 882787997719232534) (lf 79791760605869319544422404)) (node (lf 10920724719606218145800) (lf 7527046286976412385308) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 110514274869385) (lf 9372026971011221946454) (lf 110514274869385) (lf 110514274869385)) (node (lf 1056857) (lf 6124958618387998687240) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980976582788) (lf 3293523) (lf 8707755006783841157158) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 9371729702649489375262) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1062938032141598732) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 82472767504396) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419859607) (lf 963877533244899358) (lf 1108000964973805650) (lf 963870386419859607)) (node (lf 12416622745) (lf 9371873825534146887724) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 1157540563022135318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511223) (lf 9530359822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52231030431771) (lf 8043681215233716191248) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 8043699252721969889338) (lf 499769) (lf 499769)) (node (lf 67626072629275) (lf 1157533969039278148) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243663455) (lf 107763145932836) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1138699) (lf 3457321) (lf 1098960780236013590) (lf 1138699)) (node (lf 6789194545579406164104) (lf 6863008536317934354460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290619402) (lf 725156514947497992) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2105553) (lf 135249057988616) (lf 2105553) (lf 2105553))) (node (node (lf 96217938927759) (lf 3342701) (lf 9076897053841562697766) (lf 96217938927759)) (node (lf 1523892) (lf 9371783745845017919518) (lf 1523892) (lf 1523892)) (node (lf 999913480378728646) (lf 882794047180668942) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8855504637150434525356) (lf 9076473701182937939980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437673631771) (lf 954876383787122766) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 8855274920576303972398) (lf 16845889723) (lf 16845889723)) (node (lf 119311441649815) (lf 1157533966220705818) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130805) (lf 738668411596603406) (lf 16712130805) (lf 16712130805))) (node (node (lf 8191210140627843072142) (lf 6346382606463792283672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 9371927876426256826426) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 1062958370958917665) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 111063828348996) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 14093762642) (lf 2483134469)) (node (lf 99517145063557) (lf 9298059816646293913624) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 9298140910026889052236) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 115459526344786) (lf 16980353237) (lf 16980353237))) (node (node (lf 42332338626571) (lf 3506497) (lf 9076897047244492931098) (lf 42332338626571)) (node (lf 130303739076749) (lf 9298077833243826683932) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 74774172934152) (lf 59928551710733) (lf 59928551710733)) (node (lf 974919) (lf 7748515291257270468616) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 9224480030123436720196) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 9298275992726942973982) (lf 16577405111) (lf 16577405111)) (node (lf 16174948557) (lf 17248337958) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 8707745985290935238668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 7600761199080276983824) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1157540563961659428) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 7748542316153569624078) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 9076536757075279380502) (lf 4764852231)) (node (lf 10846928735012546469894) (lf 7600770212876601507868) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113263121064130) (lf 9372026966613175435342) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038159) (lf 1157560360539963508) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3195211) (lf 9076861023945032040484) (lf 95118293082253)) (node (lf 96768768655502) (lf 6420241643651337650206) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912724033677) (lf 738678858970333196) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 9076861008551869251592) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 3539327) (lf 9076897071433748742214) (lf 47832447000599)) (node (lf 8120639543) (lf 8855274919476792344620) (lf 8120639543) (lf 8120639543)) (node (lf 51132995625029) (lf 17248993398) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461493) (lf 9003074034455920082956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 121506572230797) (lf 7527055287578597376016) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9298077847537477845046) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278219) (lf 1157540564095877158) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 115458787917846) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 92919001325701) (lf 3522845) (lf 8707754997987748134934) (lf 92919001325701)) (node (lf 92919941079177) (lf 9297933718055750565916) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 9372081016405773746266) (lf 13490512009) (lf 13490512009)) (node (lf 1827037) (lf 7748272096877392019464) (lf 1827037) (lf 1827037))) (node (node (lf 17043571204103) (lf 3539285) (lf 9224263840848648126502) (lf 17043571204103)) (node (lf 16174686383) (lf 7379517371482252951582) (lf 16174686383) (lf 16174686383)) (node (lf 61029271330891) (lf 1157559254048997388) (lf 61029271330891) (lf 61029271330891)) (node (lf 130307900154029) (lf 108861046964236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330428900450345598984) (lf 954870334929666092) (lf 1108019656671527022) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 9150666019036560490540) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 1098966829831716886) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672215) (lf 6051207674188580175886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 9371864802941729341456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 7822347331036307374138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 1157540566109143108) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186097745982) (lf 11006754852) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 5033271307) (lf 3244331) (lf 9224480004834669281302) (lf 5033271307)) (node (lf 163830319906826) (lf 7379535384781250838556) (lf 163830319906826) (lf 163830319906826)) (node (lf 129207314784459) (lf 17248092168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876163) (lf 7231799291609604079624) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3441009) (lf 8707755023276515573828) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 8043699237328807100446) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 999913480378695822) (lf 945844441963970574) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523751535) (lf 9076491715581447454732) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738724379) (lf 1144027568137027662) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 8043699246124900122670) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 1157540563290570778) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 7748380186566983991310) (lf 16712114361) (lf 16712114361))) (node (node (lf 270361) (lf 8043483061248158040088) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9372080998813587701818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029609626) (lf 1157559257941311558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 135253084520516) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 13288456262) (lf 90117)) (node (lf 1319057) (lf 6862963498122637312024) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 945866983227408458) (lf 6241869853) (lf 6241869853))) (node (node (lf 5033385995) (lf 3457325) (lf 747682207921127450) (lf 5033385995)) (node (lf 4094009381) (lf 8043618171436002656284) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478226456770) (lf 747686057956655112) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876165) (lf 9076473698983914684424) (lf 1876165) (lf 1876165))) (node (node (lf 927837190414786698) (lf 3178869) (lf 9076707919149887209540) (lf 927837190414786698)) (node (lf 16443154597) (lf 8855364983772758523934) (lf 16443154597) (lf 16443154597)) (node (lf 5436465169) (lf 1157559254183215118) (lf 5436465169) (lf 5436465169)) (node (lf 8523735119) (lf 7748371178268217606156) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404224882845128286218) (lf 1144046259834699888) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 8043708253324154880046) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1107974029354909722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 7453367389375915655182) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 16375513198) (lf 13221568645)) (node (lf 810742502202318980) (lf 9372026936926361485336) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7822338331541218279556) (lf 9298276018015710412876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 1157562557281550418) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217805837) (lf 3227973) (lf 8707610890496253411364) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8855419025868775440412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1157559253780561928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081609) (lf 7453376393276635529224) (lf 16712081609) (lf 16712081609))) (node (node (lf 114908697059465) (lf 3342715) (lf 9224281872839343685702) (lf 114908697059465)) (node (lf 16577454263) (lf 7527055302971760164908) (lf 16577454263) (lf 16577454263)) (node (lf 1728595) (lf 13557309514) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 8707754992490189996044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983818403978) (lf 6862900443329807499280) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 1157559255659610148) (lf 14564384981) (lf 14564384981)) (node (lf 1144052309766652090) (lf 945833994456023054) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 13745036271623) (lf 3522841) (lf 8707610882799672016918) (lf 13745036271623)) (node (lf 12215238823) (lf 9150296715071022415900) (lf 12215238823) (lf 12215238823)) (node (lf 44535120437257) (lf 9298239993616737894484) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587295) (lf 6051162634893771505672) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3391821) (lf 7748515307749944885286) (lf 112711552835717)) (node (lf 3288719401) (lf 9371720695450234617886) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 1157532865769537548) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 7231763265011608305676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 963877532842246168) (lf 1062960570116702282) (lf 100615985504407)) (node (lf 8120639529) (lf 8855355984270085161004) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 1157516373765963798) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 9224479999337111142412) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990895282853224588) (lf 7379517363785671557136) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905947) (lf 91268123050022) (lf 52232909905947) (lf 52232909905947)) (node (lf 139104664527069) (lf 91269800181786) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 8707773012386257649686) (lf 110512261177481)) (node (lf 11342766217) (lf 7600842270470639566876) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 88519813898248) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 90169080578056) (lf 1810649) (lf 1810649))) (node (node (lf 43433863536647) (lf 3473761) (lf 8707809049979369701414) (lf 43433863536647)) (node (lf 16174686377) (lf 7600896314765679738910) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 17248141326) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057627309) (lf 137448349712396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507017) (lf 1144021519950659638) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341787) (lf 9372080991117006307372) (lf 4228341787) (lf 4228341787)) (node (lf 47834326425623) (lf 1157562553255018518) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654621749430) (lf 675618016813301774) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 122606218076303) (lf 9371909838938003128336) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 8043735281518988918842) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 1157560357318737988) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 115459861659686) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 115462277578826) (lf 1597573)) (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459208065542299652) (lf 8043735291414593568844) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6241755165) (lf 141300801060938) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 3424565) (lf 891797395997245466) (lf 13624254603)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478159274122) (lf 891801246032773128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676901) (lf 9076536749378697986056) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3375481) (lf 1062957271581818948) (lf 9346855575561)) (node (lf 1499191) (lf 8855419026968287068190) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 1157562552718147598) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 7379382255796850196496) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 9371873826633658515502) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 1157516374705487908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140459) (lf 9224254820455253835790) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 882795696314450053) (lf 3408145) (lf 137455463252086) (lf 882795696314450053)) (node (lf 1026919682631049348) (lf 6346391615862070296604) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1126029660020228204) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3211591) (lf 7453367401470543560740) (lf 95117487743115)) (node (lf 7449468943) (lf 9150666010240467468316) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082829) (lf 725157614727577612) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549839560) (lf 9002902895471056437256) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 9076743949046417866822) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9371729710346070769708) (lf 105015642742935) (lf 105015642742935)) (node (lf 185823505596499) (lf 1319022) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675405039931916340) (lf 9224263826554996965388) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51129237069837) (lf 7379454313390888255504) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 882796797234806822) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366109) (lf 1098956382189502478) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40133852274697) (lf 3293467) (lf 7305793441184017317910) (lf 40133852274697)) (node (lf 26940786647049) (lf 7379454319987958022172) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 9371927891819419615318) (lf 114912455614661) (lf 114912455614661)) (node (lf 761945) (lf 78074452492296) (lf 761945) (lf 761945))) (node (node (lf 7527046280383705464964) (lf 3162451) (lf 9224254833649393369126) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 8043564129339985739806) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 1157536164304470028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441600868396) (lf 639588120282644492) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100066162573463) (lf 981891931620196380) (lf 1126010965705211978) (lf 100066162573463)) (node (lf 12416639129) (lf 7822347323339725979692) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 909815645481811990) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 111060204470286) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915351) (lf 7527172381168909221904) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 9372062982216054931510) (lf 516157) (lf 516157)) (node (lf 67626072694859) (lf 1125991177113255974) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513899808129212) (lf 135250265948186) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 900812294115631236) (lf 3309863) (lf 9076743922658138800150) (lf 900812294115631236)) (node (lf 12416524453) (lf 7527082315773431414812) (lf 12416524453) (lf 12416524453)) (node (lf 50033081294923) (lf 134151224172660) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 111059801817096) (lf 1777873) (lf 1777873))) (node (node (lf 81605370723245044522893318) (lf 3178861) (lf 1062940778907402278) (lf 81605370723245044522893318)) (node (lf 12483739828) (lf 8855274911780210950174) (lf 12483739828) (lf 12483739828)) (node (lf 113813078204559) (lf 738678859104550926) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127393965) (lf 7748308127873434304524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 972878685320454280) (lf 927853686511222860) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 9371765740242601426990) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 882794047985975322) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 6125057700878335901710) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 9372062961325334003728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105533) (lf 8855419042361449857082) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 1157536168196784198) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 135251071254566) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 135253487173706) (lf 872488965)) (node (lf 99517413531813) (lf 7822320290746845429784) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 9150548943038434689100) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 1157562556744679498) (lf 16980353243) (lf 16980353243))) (node (node (lf 909811796654784651) (lf 3408193) (lf 9076861018447473901594) (lf 909811796654784651)) (node (lf 130304007577741) (lf 7822338307344378200092) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 1157540562082611208) (lf 59928551710789) (lf 59928551710789)) (node (lf 974959) (lf 9076545756577952743432) (lf 974959) (lf 974959))) (node (node (lf 44531361882121) (lf 3473785) (lf 1107993268392411204) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9150666011339979096094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948559) (lf 11007172644) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132188794928) (lf 7305793435686459179020) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 120409073885339) (lf 6420169578360718196752) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1157533966891794468) (lf 8120901719) (lf 8120901719)) (node (lf 140204578791643) (lf 891790798927478798) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 7231862349700968775702) (lf 4764803079)) (node (lf 3154452519) (lf 6862900449926877265948) (lf 3154452519) (lf 3154452519)) (node (lf 12027664488512367419398) (lf 9371927887421373104206) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967070927) (lf 141303753916526) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3490121) (lf 9076707901557701165092) (lf 86321394720901)) (node (lf 105015105872015) (lf 6862945487022662680606) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629963) (lf 1157507577001721868) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355549610152) (lf 945830695921139720) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 17044108140551) (lf 3359103) (lf 1098987168515080262) (lf 17044108140551)) (node (lf 9076653869361651826838) (lf 9371765739143089799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119861130453186) (lf 17248977012) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104933028021) (lf 945832894944395276) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736280076) (lf 7895981161854204739600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 8043618185729653817398) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 909818394999078950) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 107762206408726) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 84122371432581) (lf 3440925) (lf 9076680872263355498518) (lf 84122371432581)) (node (lf 10920724719606218129416) (lf 7600833263271384809500) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 729121) (lf 7231763262812585050120) (lf 729121) (lf 729121))) (node (node (lf 1171471) (lf 3342675) (lf 891803993067012134) (lf 1171471)) (node (lf 11879702701) (lf 6862999530218191224862) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 1157554856002420748) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057873069) (lf 90169349013516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117659959279767) (lf 981891931754414110) (lf 1126015363751723090) (lf 117659959279767)) (node (lf 16711622837) (lf 8855419034664868462636) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 1062938032812687382) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440148023) (lf 134149948997646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696838159) (lf 9371846788543219826704) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 8855355991966666555450) (lf 499761) (lf 499761)) (node (lf 121510733439179) (lf 909834887673495620) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663423) (lf 108862657576996) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1006739467) (lf 3506473) (lf 1107967979624972310) (lf 1006739467)) (node (lf 3959808045) (lf 7379517370382741323804) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 1157502079175065608) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 137448081276936) (lf 1712289) (lf 1712289))) (node (node (lf 113810124972175) (lf 3285391) (lf 9224480013630762303526) (lf 113810124972175)) (node (lf 1523894) (lf 7896107270340352737310) (lf 1523894) (lf 1523894)) (node (lf 8191291231262545068174) (lf 891801246435426318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 7231817308207136849932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 50029859676187) (lf 963883583041880142) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 9297996778346138517550) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 909815645750247450) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130777) (lf 7231871352502177021966) (lf 16712130777) (lf 16712130777))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 9298239979323086733370) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 1157554859894734918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 115461874925636) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 4630618117) (lf 3211529) (lf 135254024044626) (lf 4630618117)) (node (lf 125906229469349) (lf 9371846792941266337816) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 9371927886321861476428) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 141301337931858) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932939) (lf 3522881) (lf 7231871364596804927524) (lf 42333143932939)) (node (lf 130304812884109) (lf 9371864809538799108124) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 88519813742600) (lf 44535388872717) (lf 44535388872717)) (node (lf 974887) (lf 8707745983091911983112) (lf 974887) (lf 974887))) (node (node (lf 79724190736521) (lf 3219847) (lf 7748542346939895201862) (lf 79724190736521)) (node (lf 101717107859607) (lf 9371765736944066543656) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 13154656324) (lf 14027432081) (lf 14027432081)) (node (lf 16174948529) (lf 882782500161093644) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073868939) (lf 7895909104260166680592) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992669) (lf 9298276001523035996206) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 1062939682818326564) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663447770) (lf 8707773007988211138574) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 2617434119) (lf 3408153) (lf 7231871356900223533078) (lf 2617434119)) (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575234) (lf 9372062995410194464846) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587351) (lf 1157562559563251828) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3244363) (lf 1107975676206366756) (lf 112710479126669)) (node (lf 104465417232526) (lf 6862963501421172195358) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323533) (lf 1157515273583230988) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250187) (lf 1107960283043577864) (lf 16846250187) (lf 16846250187))) (node (node (lf 47830836371463) (lf 927848735286345744) (lf 9224480031222948347974) (lf 47830836371463)) (node (lf 3825639465) (lf 9297996777246626889772) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 16778535034) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 9076861010750892507148) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121508719730843) (lf 8043564121643404345360) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 1062940782329954342) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245789) (lf 129752439291926) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 110511187370117) (lf 3359007) (lf 891795196973989910) (lf 110511187370117)) (node (lf 11342766245) (lf 9371720694350722990108) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9298276037806919712880) (lf 14027399365) (lf 14027399365)) (node (lf 1827033) (lf 8707502788712033533960) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3318163) (lf 7748542329347709157414) (lf 25840603766799)) (node (lf 11879686313) (lf 8043600158137004769310) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534031) (lf 1157560353560641548) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104396091621) (lf 111060070252556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330573028833030774806) (lf 927848737299611694) (lf 1126034055449444462) (lf 10330573028833030774806)) (node (lf 1531963) (lf 9298239971626505338924) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 1157559254720086038) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672183) (lf 6124994650483552600078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 87421577519247) (lf 8043708236831480463376) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 8043708259921224646714) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 1157554859760517188) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711701987074490430) (lf 135250937036836) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1812062219) (lf 3260715) (lf 738675008666370074) (lf 1812062219)) (node (lf 163831125213194) (lf 7527109337371195686940) (lf 163831125213194) (lf 163831125213194)) (node (lf 120410282221707) (lf 725162012505718792) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 7305586267904576503816) (lf 1925315) (lf 1925315))) (node (node (lf 113811198697611) (lf 3457393) (lf 891820485741428804) (lf 113811198697611)) (node (lf 12416622757) (lf 8855355976573503766558) (lf 12416622757) (lf 12416622757)) (node (lf 999912930287337614) (lf 1062938032275816462) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 6125057699778824273932) (lf 7584210991) (lf 7584210991))) (node (node (lf 32437673615371) (lf 963886881576763476) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 8855355985369596788782) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 1157554856941944858) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 8707610878401625505806) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270353) (lf 9371648634557661675544) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 9371864833728054919240) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 1107994370789785670) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 137452107808836) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 134153707094086) (lf 90119)) (node (lf 1351717) (lf 7527046284777389129752) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9150512914241415659596) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1157540566511796298) (lf 8389369941) (lf 8389369941))) (node (node (lf 614411) (lf 3506477) (lf 9076545766473557393434) (lf 614411)) (node (lf 3020201997) (lf 8855274910680699322396) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 1157516372826439688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876133) (lf 6125057697579801018376) (lf 1876133) (lf 1876133))) (node (node (lf 927837191354318991) (lf 3309941) (lf 8707809066472044118084) (lf 927837191354318991)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 1107974028549603342) (lf 7583965261) (lf 7583965261)) (node (lf 8523735087) (lf 738667312084975628) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404368998033204142090) (lf 1144052856904466556) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 8855364992568851546158) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 1157560354500165658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 7748515294555805351950) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 16509747310) (lf 11074117765)) (node (lf 1026919682631073957) (lf 9298275989428408090648) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412634141899923931268) (lf 9372062994310682837068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 141303082762348) (lf 8523604059) (lf 8523604059))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 747687705479266340) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1107974028146950152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081577) (lf 7748524298456525225992) (lf 16712081577) (lf 16712081577))) (node (node (lf 114910844559503) (lf 3375485) (lf 8707809067571555745862) (lf 114910844559503)) (node (lf 12282290327) (lf 7600842279266732589100) (lf 12282290327) (lf 12282290327)) (node (lf 50033618231379) (lf 14094180434) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 891789699415851020) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952621706) (lf 7379409277394614468624) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341807) (lf 7822338320538517733428) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 1157560355171254308) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 9076743918260092289038) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134925950983) (lf 3195163) (lf 747680008897871894) (lf 40134925950983)) (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 9372026969911710318676) (lf 48933166948361) (lf 48933166948361)) (node (lf 778333) (lf 7231754255613330292744) (lf 778333) (lf 778333))) (node (node (lf 112711552966797) (lf 3457357) (lf 8707745999584586399782) (lf 112711552966797)) (node (lf 3288719377) (lf 6862972508620426952734) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 891801246301208588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 7305550241306580729868) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 9076861044835752968266) (lf 118208171548823)) (node (lf 8120639513) (lf 9150503889449974857772) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 882794047717539862) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027413064843444) (lf 91268994875406) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1302559) (lf 9371765723749927010320) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9371927874227233570870) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195851) (lf 141298385141798) (lf 67626341195851) (lf 67626341195851)) (node (lf 139104664395965) (lf 108861986488346) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110512261243017) (lf 3227941) (lf 909809595483504662) (lf 110512261243017)) (node (lf 97318121808009) (lf 8043564128240474112028) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270217) (lf 88520082333708) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 91268592222216) (lf 1810641) (lf 1810641))) (node (node (lf 43433863667727) (lf 3490145) (lf 945847188595556390) (lf 43433863667727)) (node (lf 16174686353) (lf 7822257243650597011486) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 1157507577135939598) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 6051207673089068548108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828750302635278472) (lf 954870335869190202) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8254906427) (lf 8043591159733843034158) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003799) (lf 1157515274522755098) (lf 65426781003799) (lf 65426781003799)) (node (lf 136356019486902) (lf 9076473702282449567758) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 105014031999119) (lf 9150666003643397701648) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 8043744288718243676218) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 1126007669787672644) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118423230) (lf 129753513033766) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 129755928952906) (lf 1597579)) (node (lf 1315075283132653572) (lf 9371765728147973521432) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463588810756) (lf 9150539935839179931724) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8389369885) (lf 1157559258209747018) (lf 8389369885) (lf 8389369885))) (node (node (lf 10403045515) (lf 3359031) (lf 9076689881661633511450) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 7527172387765978988572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1157533965012746248) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 7231871349203642138632) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3408249) (lf 9076861041537218084932) (lf 26939175854093)) (node (lf 65424633159703) (lf 9150566932148176764958) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965201) (lf 10805755926) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946257) (lf 8707610877302113878028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120407194837147) (lf 7526956208386795044880) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 8855419035764380090414) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 882795697723179044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067163867) (lf 7453376396575170412558) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 1006706695) (lf 3440913) (lf 693636813369327638) (lf 1006706695)) (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 9371909873022863589454) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 1157562559026380908) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3342663) (lf 9076680879959936892964) (lf 112709673787531)) (node (lf 61026049777679) (lf 9372026939125384740892) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849541) (lf 1157503178955145228) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549839528) (lf 9076689871766028861448) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 1062958371093446726) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410953392339) (lf 1056878) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955171892) (lf 909804097925365772) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10478020867438799962124) (lf 6420241635954756255760) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228309023) (lf 8855392017465150701620) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 1157532867514368038) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366077) (lf 1107963581578461198) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926082057) (lf 3326235) (lf 7453367393773962166294) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 8043537106642709839900) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 9150666042126304673878) (lf 119310502125765) (lf 119310502125765)) (node (lf 761937) (lf 5534662808028219293704) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582794) (lf 3227987) (lf 7453376409769309945894) (lf 7527046286980976582794)) (node (lf 3288670225) (lf 8855220868584682405918) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 945844441829752844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639371844329504812) (lf 9002650696090946486284) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117658348617879) (lf 878304192522305566) (lf 1062964968163213394) (lf 117658348617879)) (node (lf 16711622839) (lf 8855364991469339918380) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 1157536164975558678) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 115458251046926) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870927) (lf 7822320286348798918672) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 9372080996614564446262) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 1157562554328760358) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872510601273245884) (lf 137449289236506) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 900812294652502148) (lf 3375401) (lf 1062931982814380054) (lf 900812294652502148)) (node (lf 11342749833) (lf 8043591149838238384156) (lf 11342749833) (lf 11342749833)) (node (lf 1486230763086635018) (lf 141303753916449) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2105561) (lf 129751499767816) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 3244397) (lf 1107976775717994534) (lf 96216999387275)) (node (lf 12483739828) (lf 9150422816960100646942) (lf 12483739828) (lf 12483739828)) (node (lf 122609439694991) (lf 747686058359308302) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368016167116) (lf 8707538819708075819020) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 7600896323561772761134) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748119) (lf 1157532866709061658) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 7231862345302922264590) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8191210140627843104918) (lf 9372080975723843518480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 9150566947541339553850) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 945864784204152902) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 137450094542886) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 137452510462026) (lf 2483101701)) (node (lf 95119098552453) (lf 7896107267041817853976) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 9298122895628379537484) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 1062964971585765458) (lf 14832853149) (lf 14832853149))) (node (node (lf 1155085) (lf 3440961) (lf 1098962979259269146) (lf 1155085)) (node (lf 103915460010125) (lf 8043699236229295472668) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1062938031873163272) (lf 42336231399437) (lf 42336231399437)) (node (lf 909383) (lf 7305793433487435923464) (lf 909383) (lf 909383))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 1126007667170328644) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 9298239963929923944478) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 17248321572) (lf 14027448465) (lf 14027448465)) (node (lf 16175177937) (lf 7453367388276404027404) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008776331) (lf 6862891436130552741904) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 909817295487451172) (lf 5973401625) (lf 5973401625)) (node (lf 140204578791611) (lf 9002902898769591320590) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 8707601875600417259542) (lf 1543626759)) (node (lf 2751782919) (lf 7379409283991684235292) (lf 2751782919) (lf 2751782919)) (node (lf 118211393167559) (lf 9150666037728258162766) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 137449758998638) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3539273) (lf 8707809048879858073636) (lf 95117487743109)) (node (lf 855780697969049742) (lf 7379454321087469649950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 725164211797442572) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664285675688) (lf 9076743914961557405704) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 30238650343447) (lf 3383707) (lf 1107994367904038982) (lf 30238650343447)) (node (lf 3825655849) (lf 7527109346167288709164) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 16510099574) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 9076743917160580661260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958028) (lf 9371720687753653223440) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 1157536166049300518) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 108861718052886) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 92918464454789) (lf 3473693) (lf 7453376400973216923670) (lf 92918464454789)) (node (lf 97318121824421) (lf 8043555121041219354652) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 9298239996915272777818) (lf 14564270279) (lf 14564270279)) (node (lf 1056849) (lf 7305550239107557474312) (lf 1056849) (lf 1056849))) (node (node (lf 17043571204107) (lf 3391829) (lf 9002902911963730853926) (lf 17043571204107)) (node (lf 11879702697) (lf 8043591150937750011934) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 88520082178060) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 91268860657676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759301641) (lf 927848736896958504) (lf 1099008059236008044) (lf 31337759301641)) (node (lf 12416524441) (lf 9298140892434703007788) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 1157554856673509398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523800663) (lf 135249460641806) (lf 8523800663) (lf 8523800663))) (node (node (lf 86441664369572614550798358) (lf 7600977371862391160848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 9298077849736501100602) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 1157536168062566468) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227999) (lf 111061680865316) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1812045835) (lf 3522857) (lf 1125982378402889750) (lf 1812045835)) (node (lf 1342104577880981514) (lf 8043600157037493141532) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 129206509478091) (lf 725157614459142152) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445732885817342951584) (lf 6051207670890045292552) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198713999) (lf 3375473) (lf 7453376426261984362564) (lf 113811198713999)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 936862535504150670) (lf 1157533965415399438) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298226494919463764140) (lf 7305604284502109274124) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437539397643) (lf 981897981551394894) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845856923) (lf 9371783754641110941742) (lf 16845856923) (lf 16845856923)) (node (lf 122609976631447) (lf 1157536165243994138) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130745) (lf 7305658328797149446158) (lf 16712130745) (lf 16712130745))) (node (node (lf 270367) (lf 7379400274593406222360) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9372026955618059157562) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 108862456578118) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 129755526299716) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 4630814725) (lf 3178765) (lf 15838593132) (lf 4630814725)) (node (lf 99517413499013) (lf 9298077831044803428376) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 9150666036628746534988) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 1157559258746617938) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957921293) (lf 3547567) (lf 7305658340891777351716) (lf 24740957921293)) (node (lf 846773498580074636) (lf 8043708243428550230044) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551661581) (lf 74775448633352) (lf 59928551661581) (lf 59928551661581)) (node (lf 581671) (lf 882780301137838088) (lf 581671) (lf 581671))) (node (node (lf 97316511015053) (lf 3244411) (lf 8707773038774536716358) (lf 97316511015053)) (node (lf 135802102669479) (lf 8043618178033072422952) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 17248583748) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597390000) (lf 9076680866765797359628) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 837756402579759242) (lf 8043483056850111528976) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091053) (lf 9372062977818008420398) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157554857613033508) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663447738) (lf 909805197436993550) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 7305658333195195957270) (lf 4764917767)) (node (lf 100067236446375) (lf 7895918118056491204636) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570228418) (lf 9372081009808703979598) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038111) (lf 1126035157578367094) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3260747) (lf 1125990074984284196) (lf 112711552868493)) (node (lf 855780697969049742) (lf 7527046288075924013086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629957) (lf 747686058225090572) (lf 130306960629957) (lf 130306960629957)) (node (lf 137454793089226) (lf 1125974681821495304) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 10256777031044749778950) (lf 981891930814890000) (lf 8707809069770579001418) (lf 10256777031044749778950)) (node (lf 3825639449) (lf 9371783753541599313964) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 17249026170) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 134705544077493) (lf 1098955282677874700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 846764701413228684) (lf 8855220860888101011472) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 7896134305132256542774) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 1157554857747251238) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 10067230742) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 110512261111941) (lf 3408159) (lf 9002902903167637831702) (lf 110512261111941)) (node (lf 97318121824393) (lf 6862972507520915324956) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 9372063014101892137072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827025) (lf 639585921259388936) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3375457) (lf 909818391576526886) (lf 43432789811215)) (node (lf 11879686289) (lf 9371765731446508404766) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556239) (lf 1125988426924900364) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823917) (lf 129751768203276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84628054252200188107210760) (lf 954870335063883822) (lf 1126035154961088622) (lf 84628054252200188107210760)) (node (lf 4094124059) (lf 9372026947921477763116) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 1107974029086474262) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 7231799294908138962958) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014032031895) (lf 8855364976076177129488) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 8855364999165921312826) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 107762944950340) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578889919) (lf 107763280150566) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 122891) (lf 3309867) (lf 9076536759274302636058) (lf 122891)) (node (lf 163831125229578) (lf 7600896313666168111132) (lf 163831125229578) (lf 163831125229578)) (node (lf 129206375243915) (lf 725164211529007112) (lf 129206375243915) (lf 129206375243915)) (node (lf 15705342146) (lf 7453160220494521352200) (lf 15705342146) (lf 15705342146))) (node (node (lf 113811198828687) (lf 3482023) (lf 9002902928456405270596) (lf 113811198828687)) (node (lf 16443187381) (lf 9298077834343338311710) (lf 16443187381) (lf 16443187381)) (node (lf 5436465229) (lf 1157554856136638478) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 7231862344203410636812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50029859659787) (lf 981901280086278228) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 9298077843139431333934) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 88521021702170) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 747675610851360782) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 6862900447727854010392) (lf 1319071) (lf 1319071)) (node (lf 1630403) (lf 9298086864632337252424) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 1107994368642302022) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 111063962566726) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 141837671120900) (lf 3293443) (lf 135253218738246) (lf 141837671120900)) (node (lf 29140078370853) (lf 7600842268271616311320) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 9298086866831360507980) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 1157554860163170378) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3359023) (lf 9224119719063502241818) (lf 9597722763)) (node (lf 7315234853) (lf 9150422815860589019164) (lf 7315234853) (lf 7315234853)) (node (lf 8634004080183119200394) (lf 882794046778015752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837191354310794) (lf 3342709) (lf 945863681269973060) (lf 927837191354310794)) (node (lf 134702859460773) (lf 8043735266125826129950) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448785) (lf 1157560353694859278) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 9076536751577721241612) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404369013426366930954) (lf 5756068777307456864272) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 9150512897748741242926) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 1157562553523453978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702428837122097210) (lf 882783599672721422) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 16778215534) (lf 13221601413)) (node (lf 1026915284316102788) (lf 9372080980121890029592) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670170696942895236) (lf 9372081008709192351820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 1157559260491448428) (lf 6376087583) (lf 6376087583))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 9076545771971115532324) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 9298140883638609985564) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 1157560353292206088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174882985) (lf 8707754990291166740488) (lf 16174882985) (lf 16174882985))) (node (node (lf 97316510998665) (lf 3391869) (lf 945864780781600838) (lf 97316510998665)) (node (lf 16577388711) (lf 8855220876281263800364) (lf 16577388711) (lf 16577388711)) (node (lf 185823237144659) (lf 17248698450) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329169461) (lf 9002902897670079692812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 7526983229984559317008) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8855355988668131672116) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 1125990077601628196) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 1062927584767868942) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13745036271621) (lf 3244315) (lf 9076545764274534137878) (lf 13745036271621)) (node (lf 31338833174565) (lf 9371657643955939688476) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095304) (lf 9372081013107238862932) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778329) (lf 630578722004631560) (lf 778329) (lf 778329))) (node (node (lf 6346382602072256233604) (lf 3490125) (lf 882796793812254758) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 7379481342685233922078) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 1157533965281181708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 7453124193896525578252) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 878304192388087836) (lf 1098989367538335818) (lf 118209782161559)) (node (lf 12416639157) (lf 9298077842039919706156) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 1157532866440626198) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041811574325428) (lf 107761669537806) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 17044242358287) (lf 7379535378184181071888) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 1157559255793827878) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345131196) (lf 111061009776666) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 756688309946753156) (lf 3309861) (lf 9076707893861119770646) (lf 756688309946753156)) (node (lf 11879653541) (lf 9371729701549977747484) (lf 11879653541) (lf 11879653541)) (node (lf 7969930299079227113608) (lf 1319041) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105565) (lf 107761266884616) (lf 2105565) (lf 2105565))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 9076743931454231822374) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 7896044219945569435678) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858267791) (lf 725164211931660302) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 7231799293808627335180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878685320454294) (lf 981891933633462330) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8254873627) (lf 9371756733043346669614) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907479) (lf 747686059164614682) (lf 65427317907479) (lf 65427317907479)) (node (lf 139654554370230) (lf 7231817309306648477710) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 122608365592727) (lf 9372026932528314974224) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548465) (lf 9298122885732774887482) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 1157562556342026308) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708849987774) (lf 11140972582) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 13020250244) (lf 3416479) (lf 13556891722) (lf 13020250244)) (node (lf 1315079681179164676) (lf 7379535382582227583000) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459212463857246212) (lf 9298113888429124780108) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853205) (lf 1107996569813041226) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624270987) (lf 3350935) (lf 9224263834251578359834) (lf 13624270987)) (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 909815644542287880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 7305658325498614562824) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 3424633) (lf 9224434994127162933316) (lf 26939175854089)) (node (lf 11437260579666835849238) (lf 9298140884738121613342) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027448525) (lf 10805788698) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 747674511339733004) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 102814874558603) (lf 9371630615761105649680) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 9150566940944269787182) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 1157532867380150308) (lf 1777753) (lf 1777753)) (node (lf 139105067163835) (lf 7748524301755060109326) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 1543577607) (lf 3457297) (lf 9076491721079005593622) (lf 1543577607)) (node (lf 30239724216359) (lf 6641539521041959993372) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528711) (lf 8855419053356566134862) (lf 4899528711) (lf 4899528711)) (node (lf 8523603999) (lf 141303619682414) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049483) (lf 3424585) (lf 8707755005684329529380) (lf 95118293049483)) (node (lf 91277957943850287122137102) (lf 9372062967922403770396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871749) (lf 10805673996) (lf 130305886871749) (lf 130305886871749)) (node (lf 131956697792680) (lf 909801898902110216) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 9003074066341757288518) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 8855247897879028072492) (lf 135802505322647) (lf 135802505322647)) (node (lf 117661972979906) (lf 2105454) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104933028069) (lf 9076707888363561631756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164982626875817996) (lf 7527046280379342618640) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 891803996489564198) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 1125977980356378638) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 8707745990788493377558) (lf 79791760605864921497911300)) (node (lf 10920688686960707141640) (lf 6862963500321660567580) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13490512069) (lf 9298239994716249522262) (lf 13490512069) (lf 13490512069)) (node (lf 729169) (lf 6051171642093026263048) (lf 729169) (lf 729169))) (node (node (lf 7527046286980775231620) (lf 3277139) (lf 7748524314949199642662) (lf 7527046286980775231620)) (node (lf 7583703081) (lf 9297942726354516951070) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 1157540562351046668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441399271468) (lf 9076437672385918910476) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117659959230615) (lf 927848736225869854) (lf 9076861049233799479378) (lf 117659959230615)) (node (lf 12416622761) (lf 9298086849239174463532) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 945844442500841494) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511255) (lf 129751902421006) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915343) (lf 7896107262643771342864) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 891820489163980868) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 91270471270436) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 900812294652559497) (lf 3424553) (lf 9076861016248450646038) (lf 900812294652559497)) (node (lf 11879653513) (lf 8855247889082935050268) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360156401674) (lf 137449759055994) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1777825) (lf 9127706632) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 3309933) (lf 1125991174495911974) (lf 113809185431691)) (node (lf 1491124) (lf 9297996769550045495326) (lf 1491124) (lf 1491124)) (node (lf 122609439662223) (lf 1157516373229092878) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007368016167084) (lf 675616917301673996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17044376608779) (lf 1144026468625399884) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325083) (lf 8043618181331607306286) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415303) (lf 891801247240732698) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125068344) (lf 8707601871202370748430) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191210140627843104910) (lf 5829873772398985314328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 9298140900131284402234) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 1157540566243360838) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 108864805060676) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 129756465823826) (lf 4630585349)) (node (lf 125905692598437) (lf 8043681219631762702360) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 8855419052257054507084) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 1157554860700041298) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559947) (lf 3473729) (lf 1107970178648227866) (lf 15944059559947)) (node (lf 130304812884133) (lf 8855355975473992138780) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625469003) (lf 1157554855733985288) (lf 59929625469003) (lf 59929625469003)) (node (lf 909351) (lf 7453367386077380771848) (lf 909351) (lf 909351))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 9076897070334237114436) (lf 82209907429036952849072136)) (node (lf 12416639127) (lf 9372026940224896368670) (lf 12416639127) (lf 12416639127)) (node (lf 14027432137) (lf 11141390374) (lf 14027432137) (lf 14027432137)) (node (lf 16175177905) (lf 7748515293456293724172) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407194820747) (lf 7379400270195359711248) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1157536165915082788) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 9076689875064563744782) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 738672809643114518) (lf 2617368583)) (node (lf 3154436103) (lf 7526983236581629083676) (lf 3154436103) (lf 3154436103)) (node (lf 963883583378350274) (lf 9298239990318203011150) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070879) (lf 141304022384750) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 3162443) (lf 1062939679395774500) (lf 112709673787525)) (node (lf 104465417232550) (lf 8043537107742221467678) (lf 104465417232550) (lf 104465417232550)) (node (lf 130305886871693) (lf 1157509776025010188) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1062924286232985608) (lf 16846266603) (lf 16846266603))) (node (node (lf 47830836387863) (lf 3506559) (lf 1126008766681956422) (lf 47830836387863)) (node (lf 3825655833) (lf 8043618180232095678508) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 16509837430) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 1062926485256241164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186381) (lf 7379481334988652527632) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 8855355989767643299894) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 945847192018108454) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 111060741341206) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110510650499205) (lf 3490077) (lf 7748524306153106620438) (lf 110510650499205)) (node (lf 101716168335525) (lf 8855211860285916020764) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 9372026973210245202010) (lf 119310502125705) (lf 119310502125705)) (node (lf 106390194915959185433296928) (lf 7453124191697502322696) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25839664226315) (lf 3424597) (lf 9076689888258703278118) (lf 25839664226315)) (node (lf 11879702673) (lf 6863008537417445982238) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 141296640311308) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 107761535320076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48929945346057) (lf 954870334661230632) (lf 1108015258624966764) (lf 48929945346057)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 141297311399958) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975031351) (lf 137448483930126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798350) (lf 7896125277042280857616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 9371864826031473524794) (lf 1056825) (lf 1056825)) (node (lf 121510733439131) (lf 945863684692525124) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634616894) (lf 129753378816036) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 106507) (lf 3162411) (lf 9076897045045469675542) (lf 106507)) (node (lf 163831125229612) (lf 9371765730346996776988) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813212455051) (lf 10805641224) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925349) (lf 6124994647185017716744) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3408241) (lf 7748524331441874059332) (lf 96217938911371)) (node (lf 1387172460931514421) (lf 7600977379558972555294) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 999913480378728590) (lf 909815644944941070) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298240007367613317292) (lf 693631315811188748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50029725442059) (lf 1117005970372755534) (lf 50029725442059) (lf 50029725442059)) (node (lf 1126004373065261210) (lf 7600977388355065577518) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164807) (lf 945844442769276954) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114393) (lf 7453232281387094294542) (lf 16712114393) (lf 16712114393))) (node (node (lf 270365) (lf 7526974227183351070744) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9372062984415078187066) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 141300532625478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 13154238532) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 9463472261) (lf 3244301) (lf 134156257230956) (lf 9463472261)) (node (lf 125906229502117) (lf 9371864807339775852568) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 9298239989218691383372) (lf 125908377182341) (lf 125908377182341)) (node (lf 9298154428528259072156) (lf 1108000967859552338) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 42333143965709) (lf 3178821) (lf 7453232293481722200100) (lf 42333143965709)) (node (lf 1062952877965025444) (lf 8043735265026314502172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114947140) (lf 141296371875848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16711983305) (lf 9076680864566774104072) (lf 16711983305) (lf 16711983305))) (node (node (lf 114908697059469) (lf 3277179) (lf 909835983762571334) (lf 114908697059469)) (node (lf 12819292327) (lf 9372026945722454507560) (lf 12819292327) (lf 12819292327)) (node (lf 14027399313) (lf 13288874054) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9224254819355742208012) (lf 2007157) (lf 2007157))) (node (node (lf 981871590655615114) (lf 9371648630159615164432) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091037) (lf 9372080992216517935150) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 90170758905892) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 9076707889463073259534) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 4765048839) (lf 3473689) (lf 7453232285785140805654) (lf 4765048839)) (node (lf 11678318759) (lf 8043492070646436053020) (lf 11678318759) (lf 11678318759)) (node (lf 1646665) (lf 9298140914424935563348) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1157562559697469558) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293049477) (lf 3293515) (lf 7305793449980110340134) (lf 95118293049477)) (node (lf 104465350049934) (lf 8043555122140730982430) (lf 104465350049934) (lf 104465350049934)) (node (lf 121509793800333) (lf 1157516373094875148) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 9224479997138087886856) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238889312262) (lf 927848735823216664) (lf 945866979804856394) (lf 10256777044238889312262)) (node (lf 8120639541) (lf 7600977387255553949740) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 1157509776696098838) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982748884) (lf 1125976880844750860) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 990895282853224602) (lf 9371729694952907980816) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 9150512902146787754038) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 91266847391777) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067180253) (lf 134150485868566) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92919001391241) (lf 3440927) (lf 9076689879462610255894) (lf 92919001391241)) (node (lf 11879653543) (lf 7379481341585722294300) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 9372081028500401651824) (lf 14564270277) (lf 14564270277)) (node (lf 2105567) (lf 9224011622776840503304) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3408225) (lf 9076707902657212792870) (lf 43433863553039)) (node (lf 16174686381) (lf 7379535385880762466334) (lf 16174686381) (lf 16174686381)) (node (lf 61028197523471) (lf 1157562552583929868) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 9396142092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028833030774792) (lf 927848737836482614) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8254890043) (lf 9298276000423524368428) (lf 8254890043) (lf 8254890043)) (node (lf 48934106587159) (lf 1157560354231730198) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 7305586271203111387150) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122606218076311) (lf 9371873810140984098832) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 9298086856935755857978) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 141300398407748) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 108862791794726) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 5033287691) (lf 3326251) (lf 7453232287984164061210) (lf 5033287691)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 738678858701897736) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 8707538817509052563464) (lf 1941733) (lf 1941733))) (node (node (lf 783713206245908618) (lf 3506545) (lf 8707773037675025088580) (lf 783713206245908618)) (node (lf 12685058213) (lf 9371864810638310735902) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 88520216395790) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 7305649320498383061004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738740763) (lf 1117009268907638868) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 9371864819434403758126) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068439) (lf 141297579835418) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979483) (lf 9076545759876487626766) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 7379409281792660979736) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 9372026963314640552008) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 1157560357452955718) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 115462009143366) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2044428892711f22f140c98a77250718341c581b2978b1fcc3fc8bc90fea2f344b187e9178a14cc30084350f6e2f041e985010e2549c633b927111071fcc3fb8bcb0fea2f3494192850e3e1c844418bc30d7219dc3fc87f70fea19c435686ab042648fc37b5285a4d234ca941c6770fe61fdc5e587f5179a2e843a09278a503084c356527f82f249f63c18d86910719dc04a86bf0fe61fdc5e587f917921fd45e687e90cda199c93d820505322ccc37b82cb07120a3426088830ab6204c5e1892d0e4218143db527b8fe61fdc5e587f5179a0fc41f58309174249e63918d32815f1fcc3fa8bcd012a258c93c8a77015e02fc00752798c121fa41f583e303ee0e2c3db892f102a215c0d9816d24ef0ddc17952718fe61fdc5e587f5179a1fe4338866707ea0fac14e86ef0dee1ae435584c708221cfc5e1872124e149d666982851b3949ce33383f707d6070a938ccd90fe60fd41f58da3053a0a14599526f86ea0bca936c07f08d949ae70084d51c6d49a6347917ca4cf02340d252658a56233e00388cf11e62012931c375033949862bc843ca4bf0234007525d8b9614a20cac3b9032a07ba92dc2db042609c252cd25b07020df452c525b949e0e2454452598fde164c3108656a483145c920525787c6197c0f7525583fe06fa929c18f001d49463428226a49f0224065524b8cae492c470524d8cae1f5c49988dc998707fc30a8cc2a4972044487876ca49307fc1c883b507f1491e29785f4a48b1a14114524385a60a82920c41108cd48f6044800e998718cc33a444d87f61444319923d089a19d423985ab085133066608cc307f148fe2088617098d48f630786110851345668a8d1307f148ee44983d8889b14442268674a47311cc265523787f6109a91aced50d363b82226c44d09e548ce34d8ff8a463097c199522f8112031a916c81711d148ae408890ea453195c428892911bd489e49488d491cb20544728656a44b0e2430486c7051a129444288c791ce231a499c935126521164228835923620d2911c24304e148864948888a43f14a40c488cd108f2424423521d9b1e36341fc521b8d06109a90cc6b70de9485e1b89215863e0bca909c6b70de1484665d8cb907f1483e16d839504260a726d3cda71b520fe2906c20102d219b41fc488b836a0be442989111115482e35b92098cfe19f2903c39505b60fe20b2c20102c907a60fe81e8a40b1adc33e5203902a226268bcd171a320fe2900c4750cf947fe1fe800ea3fb2124479887aa3f742cc34990b0a3f3123423651f788da46468c8827aa3eb1a2433e51f3863e0fe28f8c5a30c2e156a0b4c20102d147be1fd800ea3db07f41dc81e8a3d711bc8f4c8bb1199479e46d8920a3cb1a5c76f51e39212209221bc3fd086d4786246846e8fb71fac3ed51df925221428eec7f10e22476e1ec88fb11fa225a365c7ed0fe21b2a8ecc92911ed475e466891d921224728eac3fb089e10da8e9c68f0cf910f61fe843ca3a321dc475c91911d520de4798836a39f1fe43fa87f3187a1bfc61b51cd8fea45ec5be51cb87ea0f8c15b51c9803e133a8e3c3f507d600a401382a2a38b467c23848019002001a8e1c085238311c48dfd19104f946f603e82a704f946ee8ce8846a34b021c8d2480d901a21fa404c87d100f001c4048806a37311c48c891729047246c4114d4d8046003a45dc90911752d963fa87f316ca35343cd5163803a08426a6cb650fea1fcc2db8d4d237246ec3ce835b0d2e35fc70d8ddf0cfe38948b186811c5d21e600e880390f208344018864a2c7020429d8529119a200c43c868522c521a64068868a377199c32f8d4d0bea0ffc5b2867ca373199c32f8d4d0bea0ffc5b291b78d0619f28d5c7f90fea46aa8dac3ff004e12c421451b390c621da8d8d185119545d600391750421234646d88d0a35f23cc46751ad889e1aaa8d5c4af0dd946a671c853b1bc5469e71984d51bfd4696013800ea34719b433380290ab5218e48c8862903b246440e51a188de467e00388bb233b2424400519b810e040a8ccc08508dd465e3a98c3aa32b0074106517d8fee1fd41818740a2f71fe43fa917d22f5464e8c3840aa32321f48c7c8db117d4636249846e96cb1fd43f986670cbe1aec5b2879f231717d46a6c6970d3a35348c18df6a31322ac45c5187916e461648c889ea3071fdc3f985770ec14606043811b020545fe20884c4a2fb1fe43fa86c50d8e2e5a8bdcb290d822c9a5b2c6bb0d6e1fdc3f9879916ca1d8c6a65179841e45de003917590c624643fd5163a2ce09ec1438da0a2c3021c0074b6586b619dc5b291610d2e35fa8b0c7f30fee08b41f883e302620ccc3b0855d22c645ac2bb916122e7020413e516190f2200c466869722c245bc2955163a2d60aa47058e250fee02043f987610aba1fe42bb916f22c614ac46688030d5622ec227846f0926377a455c91b11552d9633b87f50fee0ba43a08b6522d545c64848878a2df35fc70585cd1c3545b63b083290b092d965b28d4ca2d319ec6adc5790a65353634d86971c652e3e36286c718a92d9611683e307ea0adc3fb87f50fe61d8419485771ab634fc6a691691aa217345c78b910e462d928b5c69d0d2e37da8b4c2a91aad459e04082a904f9458e3fb87f322c645961938762a2c7386c1548db8a2c3386c19386971b71457e28482cf0e21) (ReplayFast.packedGroup 6 0x1fe437987f71776084c5bfc21f0d591bde5e486f70fea1fcc3fb8c25184e2eac604872317761a2c114825b1c5e1fcc1fa83e3056e371c1548b7e97771fd43fc8bbb0de549ee2058c1b90860832604c7f70fea1a1c3a04bd790a224a441d4bc98fee1fcc61287f5184e2f5c3918bc917552f5e3fa87f90de6025435f87f318421fa4338865f07ea0f8c33f86ed0d6e1ae45eb8a9b017227640fd82d10a1a1c4c47f88151062045406982bb09ee2dfc06f8c0897af1fcc3fa8c270fd2199c32f83eb07c607dc306838b0f6e24bc40a8857036605b41bb85f917ae05e460d48fb902623ea5e5c0ab001d2f263fa83f10ff21bcc14c83eb17871c7c18446f78fea1fe437986bf0fee1fcc6128c270fd219b41fb83f107d62f0c05f8a9b003e05ac5e48a1f175616841a292890e3e009418446f38dee19dc3794bc98fee1fcc612833f0fea309c39186bf0fd219b41fb83f1178602fc54d816b2512168450f4bc38d7e1fdc3f98c250fea309c3f4866d0cce0fdc1f883eb1776008410e8bab02d6070c391833f143e2a6c2d0928897770fd41f5829c97430fd41f58ba1043a2ed600f82a297430fd41f5800f1666084c03580ab05412cce1fa83eb053d2b760d3827f0d8602740688cd294ef1fe43fb86ad00ca1aaa506c7f70fe61d8a458c8fd1161271633f86aa8e93009400746b5803e003a02ec7f90fee1fd43f987e90cda199c5e68bc917961d245da85090b3a2f0c56e86b516660b2c361871311f22044457805d12c72eec224405d80ba02543f98963141a1d245da867107ee0fd4020804b025e271202ec7f30ff22f243a48bb50a121fdc5e587f5179a1ad459986c30fd20b2c38988f7101e220456e805d1c4e1c8c5d0838907e20fac146820506111ad63f98add0fee2f2c3a487f5179a0fc41f58a770e462e8418487f90fee087c10986b49777100c2ad4875902e21d253bc7f30fee2f2c4b18a0d068a2b743fc8bc90e922ed42ce850900ba1fd45e687e90ce2199c713876f0d82244c5dd8813116249ec2248a770806133a93dc7f312c628343a48bb50082012c93d89c492c72b74699929f15ba2f0c3a4805d0fe61fdc5e587f5179a258c336866707ea0fc41f587231742156c18491c70d22003c21280b105414a7e56e8bc30fe61fe45e487f7179601743fa8bcd0cda199c1fb83f107d62ccc3618e270e462e842ad830902d61a0c011929b84da089a56ec7f90fee1d2494d4a77812a1fcc3fc8bc90fee2f2c3a48bb50b3a14243f483450ede243c4088add03f220b453b80b9138a0b4408c4add812a1fcc3fc8bc90fee2f2c3a48bb50b3a1fd45e687e925122b7436089c5017a2eea5e1c7f30fee2f2c3a487f5179a2f0c3908d33253b1fe43fb929b8d021aaa94cc7f70fea1a3439f529784260c223a4c7f30ff22f243fa8bcd0e922eec360805d1a514a562bc814ea5271a042ad528f802e102a3a4c05d0e9234a2651c4110ab52f06045800e8e931d24020805d0fe61fe45e487f5179a19c433686670d864a3c599927b138a2f042678095018a29dc9498bc319464a5c56e4ca38e9201043f987f7179619b41fb83f10b42328a56ec7f50fe62f341c5860d0ff22f2428682d103f61fdc5e587e907ee2b72949c7f50fe62f341c5860d0ff22f2428682d103f61fdc5e587e907ee1c842cc8add8ede2434487880f1022214441688e10366045432b816d039e034c92b8adc97831fcc3fa8bcd251e1fdc5e587e9080610445e187210b3218143b7890d101e23542a04b1b8122003a3a4c05d0fe61fe45e487f5179a19c43338b1b0d861b045998bbb251e1d2494984cf012a02f406289c514ee07ec168860d07162f04415880f10a206d2947c7f30fee2f2c33683f707e20d1494d8ca382d628323a4c7f30fee2f2c5e185990fea2f3439087f917922c6c3608bbb0d862ccc02e87e907ea0fac3b7890f102220b4947927b1946271434082d10e922f0494082a2a51f1fcc3fb8bcb178616643fa8bcd0e421fa43b7890f102220b43fc8bc916361b045dd86c3166601743388667252a2f0423084ce9783025405e89c503f64a3a58dc05d0fe61fdc5e587f917921fd45e687e9192e11642309295178223e4408890f25362c6c5e187210b321dba58dc7f30fee2f2c02e8c972536116423087f917924a545e088f9102221bc6f992990b4228340328b1b0d3a094294dc343068a2c6c0328a0ca533017464b845908c21fcc3fc8bc9252a2f0447c8811121e1fdc5e587e90cda199c3b792978e3e156a5e0c05d0fe61fe45e487e90ce2199c32f87130a0a14042868bbb17822714267811b09f14a5616782d11636018c4e2529380ba1fcc3fc8bc90fea2f342088bbb0d82118464b529185a24a3e286811880bb19fc02e4e058ba23812946c2d10a1a1c4a945c3850f6d4a261c5860d0ede1edc943c90d250b24a4493527b8ce20fdc1fa80bd025d49c629f922712192f1600e8883081d229e3fb87f90d59220e45488690421210e433819391b6229a02ec05d0fe6258c33e40af902e210a02ed271110619dc3fb87f50d6e49ec39f871f0fe61afc3fc866d0cce1ab4355805d0aa6130437b80af1775017604a871f0fe6258c1f583e30a960bcc1bb808903260174007419382da1fcc3fb8bcb0fea2f343f486710cda0fdc1f8816b08ce28340fc83450b421dbc486890f101e)) (q (ReplayFast.packedGroup 6 0x2c5c02e83ad07b20764166810f163e019463951658fe61fe43fb8c5d067e1fd462f8723121a1fa43b7485b867e07dc2d0815a861f1fd43f987f918be1fdc62e809510b6288c0fc85a1068a459496c866707ee0fac0df87f30ff20c3c4c1923ca4fb07e430692b2a2cb1fe43f99283162e0c3c4c1800f010e022468881c719c527660b9927c92171fdc3f99164849b093441f887191fa21c2446c1f9254920f63fb87f50a961cfa40cc91110790c3e3f987f70ff2317442d8a23004a4a5438f83450b421fa44ec876f121e204444a890b1032223434082f925062c5c966822d25b6017409a83ad061d4a563fa87f30ff2317c3fb8c5d07e20fac9695283a4a21fcc3fc8983001e00943fa8c5f0fee31741f883eb25a64a8c38f87f30fee1fe462e885b14460d142d087f50fd219b4333865f07ee0f8c00f802713b21a043b7873f0dee24344878553101e2044428889525b60bcc941929503d94a0e3f987f910b6288c0fc80950fea317c0b6818b25062ab296dd2cd0fe61fdc3fc8c5d10b6288c1a281f90fea317c3f482e904762fd45cc8381074a0f6416282c113ce02d45ae52d9955a18349598bd702b54b5644a83d8a4a30fdc0439250a59b1fe43f9898325aa4b3400752d1901e24343b752cd8ff21fd43f983f707ea0f8c043808925a20ad492b8b99162e036c4f380ad0156074c379888b259a36f2951c7f70fea4a8a96bc3f107d60c2296ac7f30ff21fd462f87f718ba0fd41f883eb004a007c13886ad0d024b4e1849279175d4b463fa87f30ff2317c333865f07d60f8c0438089011633bc5b283770bf2342c5fa878318ad4b3e34186aaa59b1fe43f983f507c6034c15382b517314b2e0fc815f02324b1e41e891110594b0e2e88c5695ff1a14355485ba5824afc09880950ff21fcc4c186670cbe0fdc1fa83e3001e021c044808b15fe495c5568b1725864b1c02e814718a218ac42d817318ae17e45b28325056a33bc5cc92c98556371242dc7f50fe61fe462f838b0c1a07dc3f483eb07c606cc42788571032205442d892f03aa1ecc1d3877d06ee2fd2963c7f50fe61fe462f838b0c1a07dc3f486670cbe0eb496381b3109e215c40c881510b624bc0ea87b30c4e1df42fc8c56a58f0eb43f987f70ff2317419c87f518be0e2c30687e90cce197c0b98c570bf21df45b287b3061e2494962c93511194b0e3f987f907ee495c58b87f518be260c3fb8c5d0cda199c32f871f0e421c8c6228baf0aaa4b0c0a98533064a0ba42fc8bf516ca05c46b452c38fe61fe41fb9257162e19c432f852d0af2315c2798173187233a46ba84d71ae14b0633683f707e2007c0b54aff8cce0fdc1f58afea57f0fdc1f8866d02cd48a691481b2a57b1fe43f986710cce0fdc1fa83eb098e11ec047809108ee315c09581c124ae30e44f38aad162e03740b98ce8a577239c42052b9858e1c4a95bcddf055236b295ac08f001d4ace1c581b4a5631fe43f9850509fa30e2945c72325154abe19f876e938b1fe43fb89c4a55b195c08a881311c54aae95388dca553195c417c83d12222382409c813105d4a9e49a885a832f065c00752a582be2f5c0da52a38d021d025fdc7f70fe62fea928c08924ad4916599888a97f716043b0488b8ff21fd43f9888b17f6317a421c01d0412210c20651d9825e279a612c68f045130866f184931c211d4e3fb87f50fe631843a98c5297f71b145b14bc98fea1fcc3fc8c5f0ce20fdc1fa83eb025e0a8c4f68b6301421b14669488b8ff21fcc4454bab868a4a225bfc7f90fee1aca445c6c10d8e2d7237bc7f90fee19c433684670d55074e0e986f70fe61fe461087f5184e222c3618b33169124a6391838505ee1dbc444892912192b7623084249537103c50fc843041d276634088a692df1fe43fb82630d59222e37b8d289067205c419488187ea074c3f986f70fea309c3fc8c2107d60a8c5a486c324e9074e56e802503a6494444081d30fee1fe45bf488183a62b74012924483a72b7404a82050fe61fdc3fa8c270ff230843f481d317f614241658b49042e1aaa17cc7f70fea1d02165c2cb0d860e24146871323b222020e9cadd012a08143f987f5184e1fe461082f90082018c4ec81fb05a2143408c882b101e22040e98bab04262d2436183890519074e3f982f900ca287c03189d90fee30943fa8c270e46074a17ccadd004a1fcc4b787f7184a1fd4613866707ee0fac17c87231756084c445923d037d222e33883f707ea0344067808702590be656e8025012a08143fb87f3184a1fd4613867107ee0fd417c89d9025a021c5e48a9b019e18341c5821317560cfc0fb888a97932b7437b87f30fea309c3fc8c2101722d243618d2885f32b74012866707ee0fac08482f9042603440658aff811206fa17cc7f30cda0fdc1f88bab1792074e3fb87f3184a168419f87f5184e0e143fc8c210a1a0b440fd8add012a08143f4865f07ee0f8c17c8889101e20ac41d8893022a056c1ec80d30262074c0f88afea54319c41fb83f500c604ba56ec7f30d0a1fdc3fc866707ee0fac0e18a9b15ba1ab25e4c16b143d2b763f98bc917561bdc3fa8c270ff2308433883f707ea084c10c826d169204bc56e89d8a53f1a143fc87f704b61ab25e4d2690fe61fd461387f7184a1c8c34287f90fee1ab412d8dc70d2e38ba5ddd20f0d591bde37b8bc90fea) (q (ReplayFast.packedGroup 6 0x6563fc87f3032a065c62241958fe61fdc3fc8c5d07ea0f8c1f583f100ca04c49068a23068a16843fa8c5f0fd21c849688194832f1fcc3fc849f0122260c00785350fe61fe41fa83e307d60fc40328131241a288c33883f7061e04bc4f3849f0a06315c2f6801111122ffc0258c731926027c29488811196065c3fe8c89113e103a444c66d0cce105c2a94503893e024403281310fea1fcc3fc8c5f0716069c4c187f718ba1fa4336865f07ee0fd41f883eb07c616dc28186470c92188c313862118722c5c62881f101a603cc07e84eb13ce2e642c2858b058a1d2c0d1800f0a62224c9068a23068a1db43b1890d05d2203c5d788890e460bda449c065026207dc3f987f70ff231743f4866d0cce0fdc1f880410046045c0b3855b105a288c38f8811068a243c3b54851853a1bba281c49f02da140a41dc33907560f62281c06502620c3c3fc87f30cda0fdc1f881670a0632c224fc06502620c3c3fc87f30cbe0fdc1f181ed162e127c62b81730c4e32dc40a850394461fcc3fb87f918ba0d142d087f518be0e2c30681f7061e1fa433883f707ea06c4428880f1076237c0af86570082044c8ec449f9a221fcc3fc83e30cbe019409883f703da2c5c1f581cb02e22fd42818c45093e1df41bb481580ca04c495f45038fe61fe41f1865f00ca04c41fb81ed162e05c45fa866d07e2128625084ff82ce288a250c7f30ff20f8c32f806502620fdc0f68b170fea317c3fb8c5d0fd219b433385a1068a04dc09a8c5100ba14b42c385f70e961df4250872305d22eba250c38b0c1a1ecc943876a893f1fd43f987f918be0e2c30681f7061e1fdc62e87e90ce20fdc1fa87210b321ecc493892b125e203c40888151076237c46b88570cae1504959849b110211cc61c850309fe279c5ff812f254201840208b1f14460d0c0af44158a5a154a0cbc7f90fe6008c20a8196821f0fac1f186bb06ed01963fa87f30ff2317c1c5860d0fee31743f483f107d601944078927021e127c35f928b0f6e2f0c5d7449f821e0c3c3fc87f307ea0fc41f583e305462d7424f84a1050e4842250c49f0fe61fe418783eb07ea043c151828916b9127e3f987f9021e019440789270fea317c1c5860d0fee31743f4928b0f6e2ebc38f92d6821f0194407892711861fd43f987f918be0e2c306830f13061fdc62e87e90ce219b4333865f07ee0fd408780210942224c35f868b0f6e1ed438f87210efa311446a81d30dda1ae42ad840308a213c461c92b1093e1294235809f18ae279c2fc925f025523563fc87f30fea317c3fb8c5d0716019440789270c1a1fa444986bf0f6e1c84622871f094219b43338ca291271284032880f11aa1fd43f987f918be183418787f718ba19c43338893099e100c2088c450e4216642a0489383a6224c0e9830f07ea0fac66982a11115224e18787f90fe60fd41f580a305422d72420c841102a24543b7485b8d22109a315c6bf0ce2199c1fa83eb01220a84265888b03a51286087826d16fd043e032880f10a21fd43f987f918be18340fb830f0fee317433883f707ea04bc4f384a10e462ebc959809d16ba084c5bf87f30ff201944078195021e3112250c7f90fe601944078195188a249c42887f518be0e2c30687e90f6e1afc3f987f90ce20fd41fb830f025e279c3fa8c5f0c1a07dc33392b3013e22042678411032f2ffc3f987f90ce20fd41fb830f025e279c33683f102d631e40258a22832b1fcc3fc867107ea0fdc187812f13ce249c46a88510fea317c1c5860d03ee1fdc62e87e90cce1c842cc87b70d7e4acc2a0809f0806133c440410fa53e1fcc3fc867107ea0fdc187812f13ce019440788c310a21fd462f838b0c1a07dc333865f021e100c20881d3013e141c0d98cbf094205b45b2846919be17e4961410f8cda199c934855a80cb1fcc3fc81f70fee317441d8065144616841a2815a81ef1fa41f883eb0329019633683f707e2059c18787f30fee1fe433883f707ea01944f3812f00be018435940658fe61fdc3fc8c5d10b631440878baf22ca03dc1a18065163d03de3f987f9021e2ebc42d8c51112607dc3fa87f30ff2317c1c587e9121a1fdc62e859322ca0f6446f866d07ee0fc41f5816b00ca03dc010819586121c7c3b740f787ee0fc4336816b02121fcc3fc898300d6003c3f987f70ff231742c987f518be18340fb830f0fd219c432f80f7162e18ac1d786571732141c281888118724af407d847708a213ca07bc7f90fe6197c1fb814300ba0e8c1d58bf5173203dc0ca406587ee0fc4336816b00821fcc3fb87f918ba164c46f882b0fea317c30681f713061fa4032805917fe142c32b9259022e18ac62b80d3162e065c92b485b8fe61fe444987f518be0e2c0fb87f718ba1fa40a28147162e017419c83ad07b21fcc3fc810f175e1fdc33683f707e205ac42d916513ce017c3595165861e1fe43f982cd05922c7c9078b5c90b71fe43f9806100ca279c1668b1e821f224c42e883b0fea1fcc3fc8c5f071607dc18787f718ba1fa433883f707ea0cfc42d8a2322ca191c2c9859d18a22ffc95f8145028e2c5c02e83ad07b20764069812b13ce043c3fc87f30cda0fc41e782cd021a2c7c0ec8065162e05140b4410f8fe61fe43fb8c5d22ca16745ff859318a2191c41d885b14460cfc449885d0fea317c1c581f7061e1fa46598145028e) (ReplayFast.packedGroup 6 0x1fa40fc83450b421dbc4878911105a210494889ec90831fdc0df929d0d021fe403186ac80b706fc02086810e3e1fd43f987f718c2261403287f90fd20fdc33383eb003e0be40e18ab103ee016c60086b30a12167402c8055144e27b41a282d10ede243c488882d11f20464946809d0d7e2e845b1405b8fea1fcc1f5866707ee007c0e18ab103ee0084020871f0fee318403287e907ea016c02b8a2713da0d142d082d10a1a1dbc4878911105a23e408c928d0ea7027435f82a316c506fe38f87f50fe61fdc63087e907ee19b41f8816b144e06fc0988840837f4a74338866d037e1d4c233841725311d4e0df929d0fea1fcc3fb8c610e3e0fdc1f8866d02d6289c1a287e90b421dbc4878911112a23840fc868100ca0fd418788a7004a0be4138890b0e7e22244408753179a0ba411d8bf9173e0b1c1d283d906fe0df455880bf16c5220603287f50fe61fa421a852d187a316428086230cae180c2ff8ab10182309a0dfd29d0fea1fcc3fb8c610e3e0fdc1f8866d02d6289c1a287e90b421dbc487891111c207e4340898500ca199c1f58881061e113c4458435187a140439f85530a5a316400786230112195c0df86031561222e440830f0fe61fd44c286710cbe10f4007808b010e13da440d29d0fea1fcc3fb8c610e3e0fdc1f8866d02d6289c1a287e90b421dbc487891111f21a0403287f90ce2197c1f18467107616148be873f0822309c28288610ea62f3419986ad04762e7c95c86bf248921863fb87f30ec1203e340867c8c57183495988610f6d11f62bc814c832b1fe43fa819503a50c3e315880f07fa0c3c23e868d0fee1fd439f841b001d20f61fe802308a2109223ec6710cce131c26786b908f920ee346883c8ea71fd43f987531076314a420c1f9068a1684420815a90c324bc42bc8e710ad20ee09c8d5e901f074c3fc87f5101d205e346867c8ffb1ff45548a8b02fe291a3fec7fd15e205cc5f8481587fa19f2407c6f31029159e20884ce89ff0ff46ad430f87ea0fac2b3830e893f05fc6c3447b8fea1fcc333865f0bf21adc3ce4339902e2182187c47b011e034c33383eb07ee0c3c0e080090e3e0ff43fc87f70fea1fcc338865f07c6220433b873f093e1afc37986b7098e48fc2fc8377107a10e421d80ef01f203ec27f880f10760ce46658cb7199e09cc2e68bf086731fdc3fa87f30fd219b41fb83f1067205ac04e89eb13da274c4c7859d175520ee3fa87f316c62b0c5ab89d916790ce60fb8065058e1fdc3fa87f30fd219b41fb83f1008201a40b3814700ba0ce4286809d022e2d8c5b088310716480c41d43398fee1fd43f987e913d627b44e983390b3a4a2224fc08f07fa19c433383f707ea132c0e9849f111604bc0778e0719a610e424a84511bb5220604786670ce2220423ec7f90fea230a23dc66707d60fdc18781c10ff21fd433883f507c604ac3158093093e11ec23b847d0576227c44988c38d0e1bba44fc66707d60fdc0e080650fea1fcc44f8ab10d86296a44fc3f724ae19c41fa812b00ca1fd43f9889f0d8627b45cf8c3d013a037c656489f80ca1fcc5a88b2b15862d5c38081731afd224e1fa83e3057619c41fb812b0fe6334c67e8e25055626fc533809d1655127e3fc87f503a61bcc445849e9103132c0e98815911634a2407c0650fea1fcc3f48ab1133e296c52c850d05a21b0c40a8927101e23dc38948158fea1fcc55887e90cce197c3db87b10c021df42fc8aa89023476c38947fd82f205c4588462b87d60fd42b3d269053913fe3f984ff14cd140e1b3827a89ff1fd43f98b9f172649fc5ba430f8ff21fdc3fa86710cce0fdc1fa83eb0c56023409581c3061e074c24f8c090d0e2eec379449f8fe60fd41f58cd30542109e213899f014626d2213c09f0142296a187c0910ce20234004830f247e0ff4338865f09ee10e2187c6670ce2132c34384c707fa113c21340658ff21fcc33383f707d60c3c03281c31559065e228806880cb0c3c3f987f90ce20fdc1fa8197025e279c03281d3013e32c20cac6f31116334a032c7f30fee1fe462e83f507c60fac1f880650262065c9068a230ce20fdc187812f13ce06543fa8c5f093e13fc3908723188a2ebc91f8bff16fe012c639809d252e2d7227fc671061e065433384cb0d7e1fcc3fb87f918ba0fd41f183eb07e201940988197241a288c1a285a10fea317c3f49288893f19c418781950cce131c26586890d7e1fcc3fb87f918ba0fd41f183eb07e201940988197241a288c1a285a107ee04bc4f387f518be0e2c30681f70fd219b432f871f107a1edc493880f11be24343b5874b0b0e31442b28567199e324c0898656832f1fcc3fc8041032e311440a8a230fea317c306838b093e1fdc62e85a10a0512866ba8499196d127e03281310ff21fcc336865f07ee0fc41f1816d03da2c5c0b8817317ea128462b4197832a019409887f50fe61fe462f838b0c1a1fdc62e87e90cce197c1fb83e30e4216640cb816d03da2c5c0b98c570bf217d43be85230f6624ac40888d70a7d065e3f987f70ff231743fa8c5f00ca04c41c5860d0cda0fdc1f884fe832b019409887f50fe61fe462f838b0c1a1fdc62e866d07ee0fc424f816d032a01040cb8c4509ff13fc2cc850383ee0d140af8bd70361065e0ca849f0ff21fcc2818c570bda024433686670aa61fe43f989831a99)))) (q (q (ReplayFast.packedGroup 6 0x2f7e3fa87f317bd2f765ee8781186d2c16582819e904f236c4134c73a2da1d8a582cc390295277e58280db13bd2efe3fb87f3177e465c02e4bbf8e9e1d5c5df4c619c22300471f4c5f87ee19c41fa812d003e04aa62ec5ed091531663fa87f30bd61e6a48fc8f3123d30b62f88b64937f26fc06e8ad0977b2ef46164c578be21e6a623cc4b188e37da629c7f90fea2e143618b8898a30a9c9644c4b89ba137c6f54c498f4e37e2623c4d71c15014e0a6805301fd31166228e051af131162e785cb1ae92fa63fc87f500ca31543c08bea97cf1fe43fa80650efe30da5f2c7f50fe62f945f08be90efe2f9a61ec7cf0f112fd636081d297cb1fd43f98bf517c9014e96083f70ce20fd40294c39a58249ca60dcc1b187a37fa60dcc39183530ae61d8b870dfe30d25decbbd0ea230aa61ecdef0aca352261cc5610ad23542618c5530e7d309e04291b8983738842b18d5e98331e248eb852a9247076c0a9487f90fe1e24447892280a7014c0974c0996e21e045cb4c01810a1fd43f98b8b17122ffe3c0877f23812fe60ed810697eb31243c08c4a97c31e143c1805a97bf2f24619878118612f3671284d51be52f263fa87f317b62f843bf8bde9787124c6b64b27810a47da566c7f300b62e4c3c18b74937b1bf44de80dd15992c9659386fd16492eee65f82891b792ec63f98b510ce211a433384cb0ff22cfc5a68b250dfe2e82581c3f501a60f8c15d84690cce197c1f583770bf22c0c5d88b6d17b60aac5bf4bb188d2199c32f85f907ee034c92b84dd16fe2ba40728b6e960711a4333865f0bf20fdc06992570fea1fcc5b182ab09ba2c0c5c58b8917061e0424f4baf8efe2cea5d5ccd7051238925d0ccd7093238925cfcb370f022d525ccccdf093238b2380c7090e0201925bfcd7f0ba238da5b1cd7f06ce38da4dcc9b913aa03944d349bb96c626a407289ba96c7037406f8aca96071fe43f98b0516061bfc5644b619832305c3618b4096bb074c3fc87f518062c8637e8b3f0d86301a4eed2510ff21fd45c28b03186e036c4ee80ad0156300c3638b4c963f071c01a882581d6001c8ce8824962f07dc1a0815e95ff1cdc33e4add8c6a1f9a558c63b0b052ab620081a50a6618f40f84aa98a2e184433a47118fe21c42545c51f025529de39d86190f91296e3fa83530e661dea0e1c1ff0385291e16e82a0944f0fe417d829c93db0e2c3da49e780461a0c56e4195828e0d2c0ca49d98d1210924c2c6890851249e32c865d0995222e2d286390a2219d2444c65725560762163c889137e0b1c4f3488985a20b145cc488183f6027c30581b490a307dc1c3809d036920c63f686050e4e1eda0c1c0072376060a417c3450b42195c417815a832b16a40b3405b80b61fd43f981951102021c4c24195911200944ec405b9112016c3fa87f307ea0fac418819500420a744458b631b460a1466c41958cce19c44448195098e22040478a46832b1fd43f983f507d6309c42882a116c606540519273156121463fa88310ff20fd41f586f3053a1a2c13688a690631fd43f983f70ce20fd41f5812f13da214449388310541249e3f987f5184e2d8c050819490631fcc3fa8851184e19c41fa83f7025e27b40fd88891102034c03287f90fd20fac1f186bf0de619fc946829d0dda23fc94f86b911ce0adc4188b9f037e4adc24a8db50552382a428c67107ea0fdc097888911021fd43fc866707d60f8c26384cf011e1ae449384eb02060adc33f929f10a1249e33888890fee1fe43368467124e1a2c35548898ff21fdc444868308c21aaa444c88114b6291c0438cb100b634cc3fa87f30cce02341f583f703822ac451187f718c219c433683f507e204bc0b58c7913da289c024804b013e02745908c01184e2d8c920920f1111296e02d87f50fe61fdc63083f70ce219b41fa83f107d6008c0138029025e0c240b589ed1762289c6998c790e4a012c62384171801291e3fa87f3130b26140074a238ff21fdc22792ce921f306c20648d5853a131c3794881921e220446a844f13b3016c4458d3291ab235403287f50fe6300428487f718c21674440842b088e22cc4738915121e016c3fc87e907e20fac35586830612222c9578bb091ab1fd43f98c0107ee19c41fa8041025a23544f643438686094a4dac7f90fee2bfa487c8810fea1fcc3fb87f907ee19c41fa890f13da04b422c8afe921f22044878459121e0084084898384da01aa487c88100b61fd43f989850cda199c32f890f004a23546008d33253e113c68c855b1a3a311c29d8d27001e14c4044808b231523563f987f507ee0fc4336816b11aa289a493c6710fea1fcc33386f70cfe133c5e48c26921f32c463c810b19c5243625888f98116032246ac04b18f122066718d21110234ba44fc66d0cce156a449c607111922063fa87f30ce2197c26f88809117016c3fa87f30fee3184336866707e20fac184855b11132ec43928c46910313e461e484191fe1d4e4738830837f0b44286811480b71a0438f87f50fe61fdc63087f90fd20fdc33383eb037e016c94e884103862ac44408a27068a16843b7890f122220b447c875325421ab23a9c1f7008201943fa87f30fd20fd41f589ed00ce0b44286928d04da1d4c08c4881837e1a0453b4841837e1a043fa87f3108229dc5134841812a06fc020871f0fea1fcc3fb8c6100ca) (ReplayFast.packedGroup 6 0x4bf62ea85e10ce94bee97e828719960214981856b25f61d2c341844f08721344982869b25914c16341846d116e218c47586cf0d9a1e9438586af0d5609141ab820b0ef60bd42a58746a6071a6c87251f989a247e42125301804e109297fc7a10f9a0f6c3f352fda57a4bee34d90c6a5f3152c2974ccb8d26332c7ec52f78a4e233446588bb230a11b48ec8406a437486c29552f5a556102a979c26106360902978c5130e394ba6238923fa3d214a2665c6930d32332c801520384be08fa665d2e919960a1c042920325de469423684d1087210fc91f8ff6a5df00747fb52039996480a7aec02d1eb94a960cf81ff037219d2920c5cd2481480e2498ff6904f209c43e4ccba5d2332c90182870d324a9480152ed84f246cc8b652a58d060214227843909a211b445e91a5235e004495252038ac2157495e900299974ba4143849925da123424c89e70d060a1c34c8ccb1d523c9400a8027085214d490152df919e149a901c0852405332e2468683050e021422792df084200546655203a406149a665d20319954bb624689e70d060fec042855d0ac24af47548f25002a009c214923d0a6a422c2e692030a514bae29a8528a5d31a6c973c6931fcd14261d2801d10c646144758211041a102c366837b06760b0c28491dca5cb203413c52e3889610e2970c44f08714b7e341848d0932279c21280271c8d4b76124925aa5b70aac13c52d98a6a46bc29352d380463462968c69321494b3e00c8210a5871a6496152cd802a479a964c48d093210940138f0ea5871a4c86952bf8aba4af6227843aa5731a0c0138d19084a168c30b8674a56f1abc35592b386ae4ac62d3877aa55f46cc13c51b787f646da746c01d002a3a32955d185000d4a966659236a5470a9c13c5299823601aa94ac25904454a4643e8278a51f0ef41fc413f827e20dc402528d805a201a945c1db01fd0dce1b582f086db0db41b948b191be22c422352898d22289a1b9c37307f14a1e1ad827aa507095411f527f89264a3a939c10b014d496e00a820ca4b311c492bc55d248b134421e52438b9a10e421d84d10aba490623891e9123148fe20588a3115245c48cec869233913d604681db09ea0404158812ea45b173448c921ba3d24662906c801000e45c4431920784f6084448dc35b1235480e46688cb22e2218c8ce51f78872233426888bb08e1479e0178806a3b7029c410887ca3a7090c12082a5048a474a8ecc43f09a210e28e9c80304f11eee3dd87a0a39f00b408580131002207c05351c1864a090a8ddc32505e546e6192926ea357228c47186cea34b22dc4608863101a4676106919784f2462e122917d854a08fa8b6c01904194596044802723dd457e1fd88169c0b0ff48e94def8a76149a364c7a50e161b226b6c6910851356e1818b1698bb1a440148428962f0dd41784a27805208aa4f6c5272362103a4dec3fd247924a624c846c92370bd417849198b9a14aa488d18f08e1242647d88de92070e5451347098e1226f2417c1f9105d18ae0fb862a91fb1fb449448f38fda4a22449c59b11250b2e3f682ca91db024462e48e98b362c5a473c7ed13d9236e3f7928a916707dc959489d869e481a3b7c7ef0edd1db63f7876c836707dc0d941b183ee06c20d6c1f7035906be0fb81ae836b07dc0da47d78fd61f5a3ecc7eb0fb11dae3f7876a8f631fb43d8411983f6046208ac1fb02291c4e3f8871282bf07e40af415b83f2056a0acc1f902b105760fc815c8f671fb43d947b78fda1eda3d7c7ed0f5d1ed63f687b48e1f1fc43874859913a2162447c8e71165202e447880a909b223c426484b91b6212a410c8db1041231647e88c491af244446b48af922222ba424c8f31091238e48488ec903f242440f481b9236206a470c9191205195e474865691bf238c32b48dd91c2195a44cc8df0cad225e46e865687b322641ec47fb912e0f62003c7fb000d202e40580068fff1ffc0034d5187f646920eac1f503a9075e0fa81d6822f07ec08b41d983ea076256ec7f315b929de3fa8a769517080c545490d804e243242dc02910b527661fd89d89a9b0e3c9214831870a20c24c2c3fb130906fe0fd81be9a931fc49464d21869e496a68cc3fb2435344638091ce825f080c097412d840604b2212c3fb084904ae101812a837b07fc0de41c183fe0702243c3ff090d07c60fe81f083db07f40f6471d8ff21c72211c3fb084510a61fd84288a5f10042974ce38fe2457a210c3fb084110ee1fe843a88730ff421c4531880214c2299c4010a65120e1ff848289170ffc245416b840205aa0b3c20102cd12161ff848489130ffc2444cd98d7246aa3e6c7f50f991f9e3f987e68ef71fdc3bd41eb83fa07aa0f7c1fd03dd1f963f987e48fc71fcc3f147e18fe61f823e5c7f50f951f263fa87c88f8f1fd43e349e787f6279a0cac2010329225612883d9112a21be488886e91370f6432b922d1135332e29a8526912322441ec4ca387b2227444d4c4983b604025fcc0870236032a27dc1db24cd13d60468bf8857f13ec32e84f485730ae41ef82be963f01ec58f46f792de1bda49ac67f0d0231246f94887926a221a649c23b0d5931e634b8db098e71a746e24bdf8fee1fcc336865f18e52efe34a8dc4977b2efc3fb87f3177922fe3c491e7117d2016402800697932f245f08bde97bb01943fc87f517b9)) (q (ReplayFast.packedGroup 6 0x364c1428cc698f31a5463c4c4b85560aa46774c018d2e300434a8db098034e1c3fc867f0ce2197c45384f10fea1bdc26080270dda10a435b8d51271633d47008c4b055630029c5c6710cbe13c426a9389a2ca197c1f583e326f60ddc5e48b039606342a9c3c8a7270b1a546f54b258ff21fcc5925383891a1bca617c259047d066e68887f907d60f8c37f877f17ba066c6174b6d8fea2e243f98b8b07d60f8c3c0877f16da2e0c0cdc3770336003a5cac7010ff21fdc3f98b950dfa2e729c0c6fd16f523563fc87f50ce2199c1fa83eb11a92c965a88b2516552d4638087f90fe62d3437f8b5099b301dc13c48a7914e1ae43fc87f70fea19c433683f507d619fc35586ef0dda1ab423384b704da0a72453c68919b1171635c84868b3b19fc45345998c121fa43bf85c500ca141425288e5003a16742cc840ca6ff0b44286937d91fe1c4a923c6630cb616bc2d49246a6f7183c2fc5379805210929bbc67708aa10ec2d386aaa6eb0c549b9c26104814dc616c871c95332bf40b88a98a6df0ae415d82d504814db62d585a3086d4dae2f78530a6d3041c08082d7025d4d96468852aa6c318fc278535f829616a40b552c38d26370a8fcc7b3250a48ea748c5650a4d370e0718dc300520084012801123f2021434c869b26be3a449618f251d52096c997828904820a94192827920b64a3e8b893249d23124c042930f251e0a2413c82a5265e37146e08e91234a4674822535f810a3c6c74e8ddf218e377487d8289265e4694152905104f200bc40453578926103c9a9c46f269714d42db8530a51f335466b8e47234a467477751f3901209ea6e1c69b26be47e4071935308021afc042846926c24da46e1928f26964d948f982e9001e4d5c7a880871e1e4d9e12d8240a3e702149b3930f04fa0a9499791f326ae3df29b3c0171cdd4d7e9b380e323f2021434d9353251e370c9af828900364c3c13c82a5265e3f9a9afc6bf26d2370c947835b010a4d5c7a891f38d0a1004007808719aa335c78782f105f60bcc12d932f26be47ca9b4c68504da116499b822708720b7c97853579cde005c9ab536781c647e435f846926c24d4e34c869b26a54d96042828900364c3c13d534b8d0a0214115822904fe096c136827b26963a429b1c0311d514a3e3428ddf218e096c113928f04514d86342840125c24af4227863910b610942a3850f09964b266a884f69b871a1424684932592096c94f82270452370c94752c98926431c22792c8a6bf0b4c11351f3a69a47ca9aec6850cf94d6e2f78532a677095c18a8240a607100491e52b98802497a0c2c805109206128fcc0e3267647e495c9302a6b30e5416983f8a5731a1412d935b1c36386435f84690d32449c95c9359220d4d6e13f8289044e009479953598926021413c8877261e23ac00b86cd26b23aca95cd32f04b609041de868500524ae411382d305754d663859336a6af00b473153178f461e743099316999f333c66683f8a6ab35e46bb83f8a3f34cec34d869901c64d540128edf0512038c9aa801123f2021413c90031fee124c9875355a6a64d5412d8fe6a6ab47e43428085114e089c114827f04f221dc475928f09261b34987870b002e4cdc737528f872a3774863932f04820b4c94751f9810a00a48fc869926a71a146fa8df721a6096c9978227045209041698395251f0d1c94753518b6e46629a7c80904f11cb629d872ca5ef14ec7f44407880e228c45d846d09a24bdc21e534d85fe0dca9a5c017261d4d2616f871ca68f48ac3b753458f5a180444d534386160bb295cc68507fa00a497092bd089e139c277885b084a4ae430b84caa5b3144c21c51f987fa00a495e91f9089e157445e92d910b54d0645d846ea67f0c0c1774305860a309299dc2a501c64cbc99d533d804a458299dc69b1fcd101e203843f08764bde2ae92f6a6730a2405353378d0a09b422c86aea66b149c999c43f2663157421d532f84b608fa996c50f09ed4b9697288c09d0b005c74240e38d26038a969c46125a5038e0718fd8a6571abc994c2d925e146962bc9261087614448d25327881e14d42985325802e00bc40053058926103a977c2a504f9469621d853308aa4bf28cec02f1cc7200497a88bb23b1034673180171fa1033606880090199332e298852f0ad64bf2071cccb01c61d2c8ce86992005467698291a50a6a4bbc7fb8287010a124c207930f233a22a2991d17704194bbe008801d002a006474e8f1b08b2098c035823f0482049c08d83bd05754696143808525de469429785310ad616dc2378471092613446ee8ddf0872114c97e5305850e021434192bd089e15ac21c84d1260a123424c8425004e3b7a990c7a10f3a0f0456e531f8f461e6c1c987cca63b08ec359531b8bfa103a98cc0150476474a98bc3990f994c561a6877aa627114c21c4ccb999640628fcc683089e47e421c531190ca4c368b8827a81c71a6c07152fb88a6115497e85330a6215cc2a48674a14b1a0c6e1c44f0849038e07190a49b7f16dc29885350a134aac20740e3a5f61a6c9618085003a124c071930d10cd038e042801d09264c3c143801d041a021413c82c304f60e94108837b0676124c6df8dc31122142444388b7055e11b40718006a61f21f4986c193231e4c2e20591d9a3b211b2984c69b25854bee34d92fb25854c1e01380231c8d) (q (ReplayFast.packedGroup 6 0xa945578d971902021400b8279159b102c8c28876955f007493d4a098fee1fe433f86ad00a6263c11d929f048a1fd43f986f304fe1d8c25280bf1412283670886931c15282602982a5010a09e443b8863232a11ea252c4a51bc527ee9c58de113c7349c68e49e184760ada4efcdeb0d3a36d24cfc085133d270600e9192937f1a1c33e49b58f3a1e6c1ba85f4933f4b94236498fa396014a47ec053054a1fe43fa808504f209f413f8be123c21bca47bc0bf234e384246ac80904f9229e94f82b69107071c075487f9ac6361c58f8d0a90f7199c1f585ed0386067a23dc47b1b4121e6441840a817f1ae43fc87f5017e19fc35c87f50ff21bb425b805307ea0fac1f19389056d20c634b8dc68e8721fc13e462d923e21ea282cd391c6d014e33f80528a03242c6dc44a58d26377a23dc6931b49014e02986b9102a229a029c0530d6e229c187c3fd2411014e0298d3c83371a2c33e40f790f209ea05fc67f0ddd018e042919510ce4e6c432405380a634ba02ec08517fd014e05f80530efa229c1fe86710cbe017427b80f70e02312c0cd824312160c9403140f7914e014c338865f017e017427b830f058e1f3c3be87f90fea199c07b86fd172e1dfc5c685f30332460c3848d0681ef229c338865f017e017427b80530f9e1df49ca83fd16da31843168a0d064e03da187c7cf0efa199c32f830f06be1bf45e48c61230617ca1afc7f90fea3022187c7010dfe2f7205fc0530efa1fe43fa83eb07c60ddc23d80b517c21dfc5f986ff16e502d63fa8be90dfe4e345b7405da72a229c1fe87f70fe60234007805d01fe040c0ed8063141a1d8419384350a020fd41f880be80c7004402987cf272a229c3fc87f51bc638440428d5f00c6009400f8da5194e00bc9068e6304fe4e0a031d3950c59017633883f5061d014e3be9395114e19c41fa83eb07c6014c1bb80b500ba4ae4031830f861e2354010812e861f1fe43fa898e80c71df41f183eb00a60ddc4539395016a017404680ff020606642998531086a19b4333929d0ab501768c1877d07c60fac1bb86710cbe13dc93081f100c60ba4121805d058e0c3c6778d07061a3392163c3fd0ce20fd40958c5f2479018e32f83e303e219c41fa83f105de0ccc11f8439058e0c3c031812c861f1fcc18789bf17150c3e3f9870113bd0b1e3498d06816b1df41f183eb00a60ddc1af82e90cce197c2f9805b00ca4e5445383fd0d7e1fe43fb87f50fe619b418780d3011a003c31680950aa61d0c05a80b7058e12943898d490c9e27044f5833f11f9129647f88f70ea64a140df89e11062270205ac09500b6019435f87f90fea1fcc37981d3016a182428282c70e2623fc3a988c7037e12949c589e08c5b1fe43fa86710cce131c46a8cf50de514064da88d4861f016c9ca88a70d7e1fcc338866d0cce197c27b8b95087a14042c38327189603dc5c98b671716131c187872303a611ac7064501972a016c03287f30fd20c940a38149189628245688b9316ce2e2c0fc85a10c5a180446d85010b3b4a1444c435f8efa0f8c1f5805306ee4e54453824305de03dc1af859c81ef0ff41fa83f10112003c05fc025003e3002029c2f30efa4e5445383fd0ff21fd4338866d0cce197c6158053047e0c9407b85f30b0e10f427b899f011a0bc400781a3017e0d7a4cfc6670efa197c2f9866d0b0e2f943f98c4517e20d9c6c28d790aca34fa07bc053064a229c11f939507fa1fe43fa86710cbe0f8c178835f01ee11ec0f68acd0e022f2427b808701fe003c4c7c0b5108302dc37940f7a72a08fc1af87f90fea4c0c07b80bf817e030437940f7a72a08fc1af80890cbe0f8c0d1819d01ee07c21afc7f90fea19c433384c7241e1bca07bc6670efa197c2fc816d114e08fc03293950d7e1fdc3fa87f307e20fac06992b90432235404a92c106121a1c39f852d087a4e44079818d06be03dc4f18d49108206fa1afc05b00ca1fdc3f98bf7155e27ac1af899e81ef016c03287f30b2603dc1e8834513f6263c4cfc60d0366352447d885481ef0fc41f583090e3e016c03287f311e603dc4cf891311f635229c8c08d033a02cc07f405398561df445386710cce197c1f883e306664e441548acd0bf217cc930857909ee02340ed8053257130ae3be88a70cce197c615538d8dfe4e329d0c6f9172d2446488887c9857460c2f9939715992e565ca87f90fee1fcc615539f8b9614aa9cec6fd172d4e6e8c7917108e22f8413d5399810a11b29cbc7050df60192986d30d11994e5651188a6a7271a4c71c53918d2637229c7c6971b914e363c08b909b9b1a5c6e6538b9a66349e29d8d26a4e701cc9395389a53e0a729c3c43f0d554a863498e20a39f01cc8e7516d9c421f3c7114d398d2638fa67ac2150b39311e201801d01a13006138859c96ff1f3c69c48a7980237dc63988a71802382c3fb87f90cfe1ab435586710cbe13c43fa866707ea0fac1f1929f1b4233d46238d0122da335c950829d050a040c377808d0d6e2dfc5b185f906ee2cda8b6cc01114e33d46238d010cfe354437b4cf598024a7c6d0867f0dee229c70587f70ff21ab412286710cbe13c43fa83f507d633d414e84c1004e1bb42148d510d6e4e2267ac0850ff21fd4379848d098211b466b88b718f30a14431916c9803229c338865f09e20fd41f58c0118f24a7c14e8b250d2a) (ReplayFast.packedGroup 6 0xddc05d847711da1fcc1fa918309d60aec59d82ab0df22dd210dc67718b20f8c1f58377043e11dc476822100a61fd43f983f507e20bc4179835f230613ac19982bb167608fc155821b053e2fa45958b290f02358c0e38d8686bf11dc560887e8177087c0e2847711da19dc62c83eb07c602ec1bb849f090211cc39e835f15722b061b386951ae12ae60e280bb11da127c240835f10ff19dc62c8e010d2a11da1afc67718b20f8c1f5837700ca11dc47684d1044219e41fa918309d60aec59d82ab001e0d7c008887e8e7b014c3fc87f507ea0fac5f98bd30d8e2fdc59c449f838a02ec39e867718b20f8c1f581c501760ddc032847711da1fe41fa918309d60aec59d82ab06be2dc424f8b8c8e7b14c433b8c5907c60fac1bb88ed0ce219b4333865f09f2023c244841905e21cf42ad40bb91da088433b80530ce219b4333865f012217b4556819f07ee14cc29884eb0b16106448584cf239602ec07f421f844219dc33686670cbe0f8c10f8ac315722eac23b88ed0cee31643fc87f5162a2b042f683f7161613ac3bf8be495831fe43fa8b1507d60f8c1bb8d870f022baa55cc21f0cee316402987f507ea0fac6008ab91b0e1a043428d81053e35943d3828715812ae656184770dfe300447682210cee014c3fa86710cda199c32f80910bda2ab40cf83f70a6614c4275858b0832242c26791cb018a2b3c3618ab89803088433b866d0cce197c1f18bab83e207b42f68bab15592b0e47682210cda199c32f83e300ca016c36081d308e62b0c0f881ed17574ae4298841d25252b0e032805b0d86014c3f983f507d62fdc561421f844219dc62c80530fe6197c1fa83eb07c605b40f683771756019402d86c31586087c1784bab8cee31641f183eb02da0ddc110865f03da11dc3fc87f517561be458a8aeb0f022f9634a8e00843f087c14f4bdd9c02358c01e80810d061a146f38b6d1b5209e400e8808975719dc62c83e307d605b41bb82210cbe07b423b88ed07ea460c27582bb16760aac56283671a712d8e3498e2887ef19dc1fb8aac9677014c67e8d0b1a0e1f3c02d87a70d02340a23bc22111da2eac6ab867708ee2ab462c80530fea0fd41f583e306ee389471b8d0116c613ac5f286910d1a0a7c6d08e2f050e2cea5d5c0d3175623b460084810cee11dc5568679001e014c33383f507d6009462f9255053e03325d5c3f507d6014c150867718b20f8c23b8aad06ee1fe43fa8b631c4a2eac5ee4c018cee11dc556822118b20fac1f18489011e0ddc32f83e303da355c6bf8d01038e3002556c0910bda122223bc8ed044219b432f8473181214cc1fb84eb0b1637dc4858c7287ef19c4333805311da11cc2988419099e11dc110867907ee197c1f181f1155a067c0609252981319dc62c8b631811311641380ea981308846ab867718b20f8c1f58c0906ee014c3fa83f51c4a38dc5f286910d1a12c414f8e2f17562cee3d38b3a97cb2f946bf4c2b850e2aba604c2210cbe0f8c0f688ed08e619dc62c83eb09d6355c6bf8d01038e0ddc600ce370fea1fcc5b18ae915de2ffe3bf8af097ef1a1414f4bf1816e04ba5f4c05316da0d9c6bd82871ac92f966ef80531c4a37dc01e80810d0a3684143801d23e52f7659c8b3b0d822cd2110c22111d9107e04584b1090d0886110841e97ab1a546f9489f8d8a1b0c5ea487b80a637cc6ed8441192d107e33c85330a5e1204007841f0d02227c297422190f62f7443d8681044121ee33b8c590cf20fac1f182f105de0ddc0a480910bda21ec0cf800f01821222110c6790cda199c96b82210ab6003c240853091db19dc62c867907e20fac1f188ed06ee0bc4342868106112f761f883eb0d221a341844bc38ce20fd41f182bb0cbe13dc5e18bc9a72e314a5e1c67100a612341fa83e30576197c27b83eb164a0a7c4cf929f18a12ec602983f507d60a845d88c5305120aac66b4bbd87ea0fac02982a109ba2eac4d780df16452dce71991831c3526d63fa87f30cce197c4da4b6f8106490a5b6c05307ea0fc41f583e31c5a0a1c6d34b6780a60fd41f582e9001e08ac04382a095a31d2c3eb4a0da4ea0a1c1448cba9413199c1f58087011a070207dc6710cbe03ec27b40bf804202fa4efce130926379a4e2cbc31ae9263e0fb8387014648a219cc3390cad23f62ae852a91ef36b45b28de68a0b0074207447b8fea1fcc23d44f5810a12968df939888f71e6c3ce85b706b6470a05fc259044d014e029843f1389014e02982a50ff21fdc3fa83f507d611ec3448a230d56118425286ef0dda09fc260829d253e02fc27a8c8d198e36c40428cd9002600c440444f58d3a32fc642808519b2004c0198808817f0fd423d8a2307d61fe43fa8689094a1bbc37684c1053a4a7c05f89de894b1fdc3f987f908f61a24356805307ea288c1f182b704761d8c25288f70d321a4c6fb44a58fee1fcc3fc847b0d121ab402983f514460f8c15b823b0ec602fc338865f09e20aec35b86ab08c212945de8e330d2a37fa252c7f70fe61d8c338866d0cbe0fac1f1858b1aa213d493b447b80a60fd41f1867f08f61bdc15b447b941212343fb87f90cfe1ab4029898f04761fcc23d8763094911ee3fb87f90cfe1ab4029898f04764a7c3558459048a02fc3fa87f315a209fc37786b70ec611ec00e840b114645c445d850511fa2832568c0bf00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c71687cf1c52460c2a88e170be614ec2e58c3e80c7014c26884391799017605d80531c4a09dc12286850ce2199c34184c50d02389c6ed874f167236745948095272e014c712805d091e021400e8c6904ee091433b847b1c5a018c140871311fe1d4c46389eb0e46083c4338193231e166423849eb8fee1fcc1fa83e3173a30ec15d80d301ea06fc4f5405d8cee014c37f86fd00ba2c5259cc0531c4a01940298703272e2b3c02e8e2c96531fe43fb87f503a61be460f8a9b18392c5623d8e2c953700743918721153526d60e987f90df22d0a3a7c0531b3a00743fb87f5141a334c8ca849510ce2d1c5a281930e42103a39ec7f70fea308c3618b44883b1fe43fb87f5183e30743918ba68827014c1438e2686bf173429442778e7a2c5402d86f9162a107413b87f90fee1fd43f98c3708260d7c3b044138fea1fe458a841d186e09dc4da87f90fea104c60f86830fea1fdc3fc8c5b00b602ec61086b30e9e10d462744138176014c338866708252c5620e8277136a1cf405d80530ff21fdc33886670d06131458a86810d662ca40328b3916763074601843518221d3c71c87a7159e38fa59dc0bb0d26308259cc7f90fee1fcc33686670ec2460c21a8551186a300c61484930e423782594c6710176199c02984c50d821be40e94b1584ee26d405d8b1511da384c3d386811c192c5639e80bb0d263842578c08308e12b3e33b939708f51076341841c95870a1c5a14935803a102a20ec6710176199c02984c5136a1cf4561893508392b0e381805a926b1bf45fa441d8e06019213bc9b50d0a02ec39e86770fea1fcc49a879b0f3a16dc1ad841d0e022b04143827710fa463c9c291990e0611da560cd9709aa364a20ec68507d60fd4029829f017619c432f84f1136a1fe43fa8667083a2d3c61b86c50826301a20ec68507d60fd4029829f017619c432f84f1136a1cf43338ac30d0a0fac1fa8053053e02ec338865f09e226d439e87f90cce2d34360841c926b02ec39e93850d0a0fac1fa8053053e26d439e87f90fea2b0426a926b1b260a1c49a805b0dfa2d6a560c68507d60fd4029829f017619c432f84f1136a1cf43338ac116a23444561c6c7083b2d74209c4c5083a104c20c8d1895831a141f583f500a60a7c05d86710cbe13c44da87f90fea2b045b68b4f169a1b044cf4ac1817619c432f84f1136a1a1439e83eb07ea014c14f86951b261fd434a8935050e2d3a4dac0530e7a2f5402986851b3a1cf45b180530176381c3fc87f70fe61d848c1855d1c2e26d471685cb0a56232c8c286830d021acc6ed8e27087e007455cc53b081926d605d8677136923b633b80bb230626d2422c0852322466239ec6831bbe1fe43fb86b3087e1a146d0801d0176382c0298e250926102c45291af114645c43408e2f0ce2199c262873d0aba211443f8df70d3a02141438dc522fa09e243fc74b1bde2dca422c6830ff21fdc33880bb0cce014c2628e0b1c4a377c24981d30d0a1fd41fa83eb1c661d346118c1d0d860a7c5a2473d83a61fdc3f987611c661d343aa8c1286bf10d4359422180a6389205dc0bb1a5d03a603e80e8843f38a41438da4817702ec10f82210e7a21fc02d86f90e7a02ec3408e1d06be087c3fc87f50cda199c1438d990d2215446ec8d2718851cf6110821f0d021cf43d38d328e7b199c340866d01761a0c2a882210ff21fdc3fa87f300b61f3c34a8697272e1be43818b97188630dc8d487610ec61cf46fc8845086a4c7239ec53b121636b2240c05b0ff21fd49ce8b8886bf088410f835f00b61e9c3408d3286bf0d7c240873c90ff1a043d38e1c8e7b02ec280c6970a0112061af8221043e120439e8be10efe1b3c478880d272e09da39ec90b0d2e1fdc3f987610aba1cf436787a7108b1a046e3473da6ca23ba240c05307ea0fac5fb8677091a199c110877d0176197c24085f70122121c1af821f12162f7c8e584eb189645ea24fc6f916b512063be80530fea0fd41f583e309120244045837705422e7c5f08bae86bf088410f80bb0efa0d7c23b916d0f9e1fe43fa866d0cce1a0471c87a70d06378c2a8853b0df2310a23bc0650d82016a1afc6931c420d7c3408e3886bf1e9c36788ef03261a0c3428de31b4a007429d840e8443088433b87f30fea1e6c69e422186be08841af85b7043e02ec33b87f50fe6199c32f85f70f3a4a841ad86931b0a02043408e390d061a146f18da50a760a1c98685288443088469c435f86be242c6e6435f8fee1fcc3b1830b0ec215742db80bb0cee1fd4336865f07c61e74616822106b60d7c2c281ed1216472c6b48d4307ee33bc275808f020d0fde0e3803500f60624422814086bf1fdc3f983290ec5087e029821f16c5088633b87f50fe6315a10fc05312161a5c6de421b8f9e3062062c90b16c502ee33b80530fe6197c1f583e318b2088447684770176355471680c503da0ddc6bd83670436460c2758e2916761f3c0e38af08437014c05d8bd508ed031602980bb08ee23b41fb84eb17a902ee33b866d0cce02ec2f68aad0a62106494940bb88ee02ec37c867718b2088423b80bb04360d7c24083e307d60ddc10f81c511da014c3f983f500b61b0436187a703a62cf4239829f0542031434787fd1b0112061f183eb06ee014c3f983f51b0e2f7434286ff053e2db459e435f843619dc62c83e307d6) (ReplayFast.packedGroup 6 0x1c7c39183090fa22cbc3638ba68fa31b043618b2c8b271834098865f07c607b40b680b5012a06cc42b892f0f661c7c39087230262197c1f181ed03e2023406287f90cda199c1f883eb0b261c3401380250ab60c245d286c117591c368ff82c08b7b1e7c69e45938ce2199c02985519aa2131219cc81310a90b2e16086710cce014c06289130443288c26241d38fea1fcc2f783750f3d03160298d28816b0b044ef80530ff219c4333865f0efa288c2628221016a03140e987cf1c52460c2f9896f1c2d031602982c1016a08843be86670cbe031416585f2818b277c1608053016a088406285cb1c2e0b2e8c18b62818b014c05a8221018a277c1608a2304ee014c05a8ddb091e1254110805d0ff21fdc35584590d5a1df43f983f507e209c41028025067238a43e7806500b60b2c9348b570aa2348456082f0867302d4160918324d2154205ac2210ce2199c02982c11446131402e87f90fee1aac22c83f507e21ab43be89df0cbe0f8c48987cf114209c419c8c2104ee460c01285f31652172c15b8b1501690ce645082210ce2199c02982c11446131448987cf0efa197c19c8b3b0be6460c9c7433991420884338866700a60b0451184c512261f4c3e8805d0ff21fdc35589df0fea1fa41fa83e30b7a17443bf8c1f18461bfc38686fd16fa301c15e80fd086a034c57e8c1503ea075c2c983389677244c3fc83f507c6305c37f82b716f1228611086710cce014c1608a23098a244c3e787f90efa277c32f929f114236946c79183092617cc6cc896f8b961be460b491388ee074a450d29f0ce2199c02982c11446131402e87f90fee1aac21f86ad048a1df432f83f507d6228414f847b0be6460c6108c2b1bc511ee3fc87f508f62d045aa86c116a5228611086710cce014c1608a23098a1fe44ef87f50b96244c8c18b291141244e11086710cce014c1608a23098a1fe43fa8c211143074c3bf86f9183d11ee13f87f90fea2e3c23d42218ce2199c02982c11446131402e87f90fee1aac21f86ad048a1df44ef865f04422284489896f092636845b98aaf0a46172c13f85f308f525be1608a231bbd244e1608a231bbe1fdc16082210ce2199c0298a23098a277c3fa849303a625bc338866700a60b0451184c513be088424981d30fee1fe402e86ad0d56228421f82451b422abc361874d183922864ef82c1144601743fc87f70d5611643568245087e19c43338053098a088494f92690ff21fdc3fa8e2f1bbe327c6e287a70926005c018927f183e308c450881b00a2013c34d83450b421434168876d0e2223ec489455193be014c70b85cb0cce1df432f85f30582288c6ed8671098a1fd43f9866d1c4e154429d8c0b188230fc13b8781004a2c545f14b398052089a594c0531c2e124c6ec4b1585820ff41f583e3247a0dda47ec47109a223f421e4ac187d60f8c981837692df1d34611474f86ce09f2160d16b0ce2197c27882c1177e36c237bc01523a50b061f583f500a64a7c14f805d12de1fe43fb86ad13be02141608bcd0dee2b0426a8287191a4c6459246f78582014c4ef8bcd00ba1fe43fb896f253e021435682451bee327c6d08033050e005499142c180ba1fe43fb896f253e277c1f583f500a60a7c35682450fea0b0464f8e251b420a1c00a8b4d169e0834360874e8583277c0298bd500ba1bdc201929f12de1fdc3fc86ad048a0b044328695191a364c143925a858302141f583f500a60a7c3fa87f322e222ec9cc8471093212442db82c106b62f843cf8b6d16a209e2160c27d04f60b04688828724492b3e3fc87f51712267c3608b84843f014c10f4ac380a638a41448cda93bf382c4ef86931216384254dc08d189128763fc87f500ca2e5c3bf8b8c93bf277c6da49eb97de05c455349df8d2e382a476c2872419231e2e88367184d21ee02989df1c59140639e8c1c893f05cc55e447b8ff21fd45b0427787ea0fc41f583e308f61264660849308f5017613b86a100b911ee0298ddb092a334a20ec32502950176342805c882719c432f83f507c613dc15d8b248177007c5fc405d80a602ec02e8e071b2e0a1c7058277048a1a0c3408dd51c1a465443388d1082610ec2ae86931c22460c6f78500882702ec9c28e0a80bb09dc12280bb00a619c433386830d021a14262805d08260fac1fa8053053e1fdc3fa8e2f1b42377c2498287168e2a6c5a244138d0a0fac1fa8053053e017433880bb0cce1a0c262868104ee091423d8493093e10e4268841d1b46104c8ca874fa73216668c78866883b124c34283eb07ea014c14f86710176199c34184c5136a19c405d865f09ee199c0298683098a074c34283eb07ea0a7c13b87f70fea1fcc1f18a0d010e107437f873d0d86473415b80fd01ea08ec57e80cd01961d8c5dc8c390ea2052c50e81351abd127e0e987f90fea19c432f84f116ba2c845618ac088f71a141f583f500a60a7c02e86710176199c34184c50d020fc41f1921d050e26d423d86951ba111ee23b83f107d60fd41f1921d050e37843fc87f5093e1e9c59d88ed1bcd107633880bb0cce014c34184c50d0a1a041f883eb06121072031c1d30ff24e5c37c8b7a80bb1a1402983f507d60a7c13b806300a63894340868301761fd4338865f07ea0f8c02e847b09e22ff4688887b0902098c15b447b80b6014c6ed8e2701761fd433686670cbe)) (q (ReplayFast.packedGroup 6 0x63e3fb8063036203143fc8c1d0e7a0fd41f58053031e0a820d8c2cb03610e1637e86ff133d0b2e04289de8363018c3fc87f7183a031448981b10df2377a0d8c0c500c61fe43fb8c1d0362244c02e86f90d5603143fc87f7183a1fd461186c3087e0b2c00b82c108b2327a165c9df05821fd43f9930f0816228c45d846f0b6e4a1c3cf41b180c6031405a80530ff21fdc3388667070a13144898c1d0df238da0c7c6710cbe4b22031c2c11446063c00881b10596031405a82c113be1fdc3f983f107d6127c3e8918312161d842ae887b00c6124c13b88f7004a0c2458b40638fa2242c0c78011059606c424f83f507c60adc338866700a6131443f80631bbd21fe02e87f90fee21fc9c3840a90ff1fcc3fb87610aba0b0445291af00c621fc717487b816a38ec6f3887b1c4627b629d89ec8fa30b2c0c780b514de1f4254ac62f0766226a537c9df14de09dc0128abe94df19c43338053098a29463a689b580a60fd41f58e3314a200941508ac31369294602983f507d60a7c10f89b4893f19c43338053098a031416083fd00ba0fd41f5926905f219f454a918314a2074c14f9255152e2afc44f879905d211ec24f8a6f0ea2087a537c7f90fea29ba55fc9df018a2a660718c20952f277c06280e31b092a5602e87f70fea19b43338c3094df2ee43618bb694a302d43e84417858219b4333843b0a5e105c2ad418f831e1c32450c05d0ff21fdc64981068fa72a5457c817117a106462f7819e831f0b0409882cb0362063c0c887d301f6023416388a108270fd41f5805305420314338865f07c613dc15d8a51195a3404144841294a3014c3388667099603144ef8bbd176122861fa83eb00a60a843388667099603144ef865f07c6126465684f705762ec45378ba081f70fd41f58053054219c433384cb018a1fd43f9865f01f61e7c2fa88a11582227e3fc87f5135e294444f8bd294a31fe43fa8a990d862bec0b88a96935f2cd45288171157922861609183114103ee0498b6507ea0fac02982a10ce2199c26589df018a0b041fe805d0cda197c1f1835b0cfa1e6423d8abf135e0adc07d890b0b0e2b3c6c284a1196e1d44071828916ce2cc2567c52307ea0fac02982a10ce2199c2658acf1582127a567c3f507d6014c15086710cce132c06289df0ff21fd45358acf0d8e1b142358c36959f1fe43fa8b2115f605cc54b49af86b626bc1fa83eb00a60a8406286710cce132c23d83f507d6014c15086710cce132c16083fd00ba2b0424f8a0d17762d9c1214ac1818a277c24c8cb0893f127c52849af80a619c433384cb018a277c6bf84a1196e0a244d78b26957f0fd41f58053054203143388667099611ec16089df0fee1fcc21e85330ec2134452b85cd094232dc1448b2694af277c06292c31c411f4e3e980b519be014c4ef8b990cce197c2fc8d870ce2132c06283f507d60f8c150837708f60a241fb817f16690fde5158abf02f22aea0c8c0870112277c06282c115820fdc0c88a5687ef2b045b282c10ce2197c27b843d0aba04c44ef87f70fea1fcc33686670a4617d42c3879f0ec60d6c185890b1ad233bc2e683f6958319c432f84f7016a2c0c4ef419181122d9404383f507c60aec338865f09ee0b2c06289df00a6064413f8b330e062a4c4ee86ff159d2a4e94f8cee83230fd41f182bb0ce2197c27b80c50582014c3338b2503220884537419187ea0f8c15d86710cbe13dc5e480c4831f199c1f585930e1a063c0c8925494df1c048bd89ae94d7277c0628a570581063e3fa87f30cce0fac3cf818f24a9295e6e18b72935f1fe4380938092df0fd41f182bb0ce2197c27b80c513be33a46bf84dd0556314c59248a18e9a36123e9c0c5016a277c02986710cce0fd41f58089011a0a84265812b1732337c685872585122af44d780dd01b6267a0d8c2c1144606c22dec11b00d106c6098865f07c607b40f8808d0e1a02d469e81310ce2199c02984c50362197c1f181ed00ba1fe43fb87f50b7a1f4c39288a117511c9602e87f50cda199c17a82f91a66156c3928c0e8fa72c5c0e9c05d0fee1fd4336866707e20fac0e983088b7b03144ef8389892634721c2ca23058106c6098865f07c607b40f8808d018a014c3fc81b1070a0e241c587d30e1a16f42a8896f238e29443608a5692df02d402983f507d625bc43d8a5114d6087414f496f80ba1fdc3fa866d0cce074e0e9873e836304c432f83e303da0b0402e87f70fea19b433381b10fa6164c39f8a2303a7074c2a945bd8262197c1f181ed016a1fd43f9818b031a16f23e9c1310cbe0f8c0f687f50fe6164c3e9818b031a1e7a3e9c5930262197c1f181f103da0234386855107e20fac4b785350e424dac9c58de100520c243e9496fa4f225ba2a8c0530ce2199c2a884ca92df03144ef87f907e20fac4b7830914de1b04535496f804a00a48d1827715251f463a68e3e8b2702d469e41b18c1a04c432f83e303da05b405a85930e4206c22c9c1310cbe0f8c0f681f10b26014c33886670996277c02e866d0fa22b044b7802905f209dc2ad8b15a4f22e9257ec72317492b063e8805d0ff21fdc45081310cbe0f8c0f681f112df023438648a184321ab23e8c1310cbe0f8c0f6859300a619c433384cb0c1a05b406280b507ea0fac15187d103631ecc497885703611f4e02e82f91a651f463fc83f107d6) (q (ReplayFast.packedGroup 6 0x1fdc3fa890b01f103ee02983f507d60f8c15b8b25053e49a4418405b80b61fe43fa83f507c64e5c07d82b7274103ee9cb8d3d00b603142db80630ff21fd4336865f07ea0f8c07d810f1216063c50e8c4f0576162c275870317cd043e9cb8d3d018a2f842db818f1a7a018c1ff87f90fea0fd41f18a1d17e60aec087808f24be076c1928b0481f74e5c69e80c517c216dc03187f90fea0fd41f1855d031e28745f982bb021e03ec192892281f7157429987f30fee1d8407d843d1835063e37c805a81f71fcc3fb855d0ec234f403183f507c6287415d84eb0a66306a062c06307fe01743fc87f507ea0f8c33e80fb031e242c15b80c524d206c40e0847f17221bfc62a41c19a2212020d8cd3d0f4e20c2062c3f507c6063c48582b700ba018c1ff867d00a60fac14f80c5164a0a1c34b8d8a831f34f402e806307fe19f45bf80fb80c6014c3f983f507d60f8c032805b12261b0c23a847918662d5c380829f114e2e4a07cd3930e7e1d0429a82f500ba1fe43fb86950d2e1a4c6ff8dc90d5a1aac511929f048a10fc6f18da5043e210a062c06308ea11fc23d40b5803a02ae50f840c812712c44f340638b26277c06282c1012603e4055918300c602d40128a99018a024c07c82c1015602d4012918313be038c4da40b580c60b0404980f90156460c062891313be014c1fa83eb054209dc52880b480c70b0404980f901560314489806313be014c3fc91c7004e1cf4014883b141a105c2bc8cb3093206c207cc0530ce2199c2658027098902ae04989df00ba1fdc3fa866d0cce197c0558027004a154c07c85f501f6063c39f866d0cce154c4fd8e1d1b021734605418f8cda199c2a987f70fea0fc41f5871f13c60c246078afd181903ee333865f01f217d404980ab004a009c06289df00a60fd41f589c51652173414f847a81f3024c05580270cda199c2a98025018a277c02e81d305f227ec1c487f70fea303c58a8c0c8157024c02e80530ff21fdc1fa83eb01560a8c10a86ac81572b040628cb1051202aa05ac7f90fee1402055c0c50ff22d0c48980ab018a244c4ef87f9036202d2055c0630582277c5fd83851aad024e07d80ab018a0b041fe89df00ba014c333865f07ea0fc41f583e3001e024c043808d0542063c24c84a104ee20f407c85f5199e173423d40f9858219b41f8857924c203e40b5814c831f017416083fd001e024c046867d07ea0fac02980870542282406280fb122602ac4ef87f9031e49848b480f90f32227c65b8d7f051206c20c7c0ab05820ff40078093011a2fec1fa83eb00a6021c15080c501f6244c4ef87f90cce197c2fa847b22de06c4144818e83630e145a1418f93be03149618cda82d30a2466c409385820ff400780fb01560314338865f07ea0f8c27b82bb02d22d94049818f12261bfc37e8b770d8212020b4c3f507c60aec06282c113be014c1f589bd058e0a84209849922f62e841558cac812702ac1fa83e3057603ec02983eb16ca05a414f8093031f47046e2409381260f8c32f83f5057619c427b80c512261c0c4ee8a9282d3199c16080ab0ce2197c27b92610bea10f42c080c501f6277c23d896f0b9a295a07dc2c10ce2199c0298220816b4b0c71940ab80c603144ef8d57016a02ac2a882cb19c902d603180c50582277c2498a231a8d02ae031870d1aae277c338865f07ea0f8c055808719ca13dc15d84dd05562dda055c0c51226197c1f1870d015607b402987f90fee199c1fa83eb0542070407d85008157018c06282c113be014c33886670cbe0fd41f583e3011202342658cb3054207c41638ce509321c92031c0c500a61fe43fb87f507ea0fac031818f016a316c3628b5f05420a7c012870d00c602d43fb87f502d22c641fa83eb00a603140c787f918b61b145af82a107c6021c055849f057627a468080db173505a63fa87f700c602d41fa83eb00a603140c787f918b61b145af82a1053e0094928870c816b03140c780630582014c3fc87f707ea0fac36086c716b20a7c99b82c102621fdc03183b10ff2063c06286c1189a0fd41f580530d8e2d64150829f00ba277c249848d0cda0fc41f181690abe02d46448c9f26f206c424f84351626021c5ca8135056e22845e340b583f20b041fe87f700c61fe40c780c50d820fd41f580530d8e2d64150829f004a277c24b8499092211dc05a87e902ae2184589862f0766239432b893710b21f64459800f093e2824555486182621fdc03187f9031e031436083f507d6014c3638b590542277c24981b11a391f4631783b32499157e3fc87f70fea28843608a24876303140c782c10aba10f403180530fee1fd4338865f07ea0fac27b83b10d821b145af829f05420094043870c876303140c7847707621d5c3a580630262014c3fc87f70fea0fd41f883eb07c6316c5e386c706662d6494f829e876315740c780c505820ec42af87d12306288c61047d190c238821d8c0b50aba1f44160843d018a063c23b862913be125c24c849100c61fdc3fa87e90ce2197c47288df126e204c3eb83cf07660ec427b80d3022a21ec3608b9b01ea27a243dc7f90fee2c4c07989e48fa32184636473d8a4629aa0c7c2c10ce2199c0298221031d127e03186710cbe0fd41f184f705762e52165c4dd178506c632f83e31aa207c20c7c063018a1fe43fb8913183a063c60286fd1a5d) (ReplayFast.packedGroup 6 0xfbc0fe81ff07e6080451a8a4b04e204e411d814b14e604d4686413983fe07f451a820301fe214c52f40d7995e007c63b81110092010c1f483ef004a0fcc1f08d151632346c004801103fa1e5c55a809b84e2193c3378661040607f410080d70476052c56c8d0d02722bcc03e8ce1020202040428d0f0136348a06bc20303fa03fc56380d719c11e5e68d83e907de0fcc1f08d15040607f40ff864f01aa05bc67081af020221544628797155e09fc066847311af02146914797840607fc1f483f3091a141c066829f010a1afc251464f840607fc00392f510c61234596820c822332bc58c801f18ee00440fe81ff040227d44ff811102de05cc50b87970c0e193a3cbcd1b03fa0804509840d082a22a40a6880b005e3432327ccaf1632346c088816d040207f44ff81ff13ea05cc0b88a0f0c9e285c012879711ae1e445988a19125e215c45948d7840207fc4fa81fd13fe04440b68171141e0fa41f0837690a7036c670479787de0fa433482010e3e14ec1848d25141617ac39387c91431193e1008a1703fa27fc0ff89f50cc219a42fc877d0f2e1e4450d8a190c5e0ecc459884f12661f6434987d6822308040ff89f51632002400881fd1a1e067c08885ed1a46214c303864e90a708040fe89ff1a36284c2068415230a053450a8d0d02760214003464f83fa07fc0048caf1a1e067c08885ef004a0fbc1f486690402193c38f83090f92282c3938a188c9f08040ff89f5035e2154409885311ae213c95381110a46343c0fe89ff0012004429f86470c9e2ccc0eb83cf02292cce0fe81ff033e17b469185b7040227fc06c80d501ba4712088c00903fe07f4687819d033e08044fa8b191a3619bc33086691a4a154c50986070a7606bc42b892f166204442f94b318efa1e4450c8b2587161eca088c20103fe27d458c8caf0cde19a42a98a130c0e06bc8ef8d251a3614dc00481fd1a1e06741ad819f0b6e27fc633801f18ee07cc2f88d3b164a036c06a81110e8618bc44c4b2583fa07fc0048d0f033e17c40ce820113fe198410183e119c2040459887e516492cc610081fd13fe0f8442792a703ae18bc50d879711392cbe0038863040607fc97a8211091a2cb613f80cc9653080c1008245009201bc6384b258766286a20ac66f0cd21052590c7950fc92c660138cae813711fc2f6847314d6161204cc20303fe026404d8996962b0dac3ce49e98a2a27a2589c34f068e0902582c025053208aa581c36900b92bf604681db09f6067457dc61503852b3e22c8438861b36cc1868d4a8feb00e426b87f51001088e1f683e5068e08a4111868b05412b0e168850d0e2116361a285a102ba4b1c08b45898b1a196c2c44ac188020ff41ff863909e619ac2c1476b868a1daa55fc64303e12aae01b802d1d1d2aa655582f323da0ee40f7857515512aae1df873d03de2aa631b85329533173c2944a978486090417782f3076e0b541a7830100b90a5e2d585a308750a5632c866509ed0a4614b829100b90a3e147829500b92a4e29391b1081929de1e0863b0ebe1f9a23bc477087929be1cc8a7694d7023c275848694af1aec33e432b8656090a528c5630a4d289612c80210d0a4cbc11480bf144709041de834700a528863488228943f1f1c3e686590c261f9c3d14a1d878e190c0f74a0d8c261f2a504c219047d27ee12d834d048127a616b80f50255279629d86f693c718d43cb87e293bf16c42d6885a93bb00a43488d6d09124de42d586330c1e144403149c5887210f410fc631043d26f62e592e8936b16743d9496f8c3a070a489c61b0385243e0108269044d242e0108269045124162d1858a920718f40f748f78042096445048a78c2e018a450c227072a08a2266c38d0455132626686650991227e0109294913b18fc3f2488b8aee1d9a43fc355029521ee2e587f890c3158492048598bd614ca421c263047d20ee3af8adc843f169410f483189ba11c23fcc4710fef47a429547f5917649b23f9c611098d1fa61a487248e7b0efc0a4863d03e11c9616d838f00b91c3612d86b08e03080c10080210e0110760fe820108391c0612c80668def1b1420746c780fa202a362d1b10a5119d631e81ea8ce3168c336c63900c5199e3cb82f28cbf17ac244465389264e622e2c3b90c6e06640f64593803a243a2afc0870236007c05d80c907370e6c92a4551811e1aec24445018eba4c52250c5a30a5a161a24fc395092f0e3c17844918c9619443298781075247e2240c57b0a5d06ce306928523be1ed41b381b288f7050c0b3433f867e1c8c3b54477820a040c31e8149077e02340f6444d895e171220bc5b506b205aa209c5b502cd0fe6350867c87eb1b4c38e43f18b0210f21f5cbd702b50f8e3428224876319e4356438989824c021c2c6110c2e14c2096c0cf01920b74096436d806a208c41a80eb24ae0502130c261063a0902029c05326b10be602992fa8597014c8d242c780a64a92160c053199509de02992fc8443014c1b6421f80a62aa210ac0531115074e02989028383014c22641b180a6330a0c7c0531139043e029924880c7014c33a405d87f2014e03180530d760ffc02e867c81f70a1c37b40f993d62c3a02dc1731511014e0298d2900b634ba062c8d112090196940829e80b7018c1ff805d0cfa34f4062805b0f4e1dfc03286c300c6244c23a80fb00ba)))) (q (q (ReplayFast.packedGroup 6 0xf8465189170eda1d2c3f347ab83fe07f43ed866107c238ac59687e30ffa07f40ff8a3f0c5e1fb4101899d03e62cbc55182d10a1a328c44d89170f561dba597c67307e61c72596c7ed03fe080c4ce81f30ce61d2c3b6891719462c6616482d114aa4d24551489185e61d7c29943118f4a2804188879f11212bce39a8a9e91231f6c71581ff040626740fe889115461b0436187d314aa2b64654804b00922a3c3548a4c95b3080c339866904022b6435484612392019a56cc20307d20fcc100806f00d209b45da489183fe080c4ce82010d4a1a8c526806f009232a2188c66107c21f9c1c087ed03fa07fc51f83a70406267450081f30ce60fcc3a5875b14ea04d419b871d15460b4444892c506211f6e33083e10efa1f943ed4ac7840607f44d182d115d52ad60fe81ff15da05cc543405b83fa07fc02d49f383fa07fc10089f302e627f2546caa502e22c32539c1710c1a2c3a500c1fd03fe0804500817113f1297e3f783450b42492a3edc66907d21df43e5820303fa07fc33987fd1496286c4e48a5f0fb60b241688b9f26922faa3edc1ff150619a41f4877d0f962fbc306838b03fa2ba431783b30402284410189c90fd607cc5398ca312721f6c5468beb0e9a2fb43518bcf0a16167c44d4a8d83e6328c480820315862722539c1fd15d218bc1008a11040627243f581f306820d1458e8bed0d4a2fac28686a90e222f3c47f859f11c9297e0fe81ff0ffa19a41f4877d0f96292c50d867307e61c7437c8bea949707f40ff87850f0203e250dc1fd03fe1dfc02dc05b15dd28661a383328f7718443dd46158c2a495250bc439087a10fc2ae8a92942b0da417841fb850a08320fbc07d254502960fb81fb00ee02920a4c1490c7a07b2509c07b1015153e2a6854f00c5283e25784889417020440549ff810649024fac43b0a2210f24f1c27b13a746cc10849cf8d6e1e8a4e6cc4504f9272e244850f0915271e35b87b90f41270e01684dd238926de460847093570c0c3a349a58bda14ca4cbc2f1068e0bca3f4c3b504561fa461246718a1e0e1429986710a61262e2a18d1891af15dc21e485b87f6216a445c01f22c121e629491d70f0d2176226863309110f2e18c82fd05d9025e04b88d683af113c34186ae812f01dc10181ff012e2434445885c812f075c239885d00ee262c1e5842b0cde19cc445801f08ce21e404b498b840607fc03880c911171a5466a487988821a5464d485d80e2217420a8d1e90bf159410d485d80fa3382429c3f307c20aea427c0771989075e0eb820303fe0fa41f980710d7211e404c864f019a0324012829e812f025c04d41d783ae1a043cbc3ff0cf9075e2db81d700e2121c2468797040607fc4868d1b1a6220ee00189e48f2f01c410181fd0202193e327807319c1193e6558073195d164e34b8df488fb19cc33491b70cfa19fc2674099840607f40804097840607fc04c89cb012e2a3220ac20303fa0fae275810087a3360c3498d7c86730ce434e86951b810f2e34a8ddc867337d4125c6971b5d075e0eb820303fa07fc038807d0496020403b83d107960ce21e8c3ef07d20fcc1f08ccf0bda32d219cc66f040607fc1f4867307e6243419c829f096e1ae40648a6b003e119c04d83d11ad617b46eb43d187a217b46f6844119210f466b7844118f90ce610181fd03fe0ce406643cb804a032419cc4730201092e0eb8cf90bda02046734207840e01f467b41d79a46075c103c07f19c10766220809a83af080c03881fd020203fc330867307e60f8427882b7027201c4042866103fa07fc1f08e031c12064434987e51c1e0c9c44541d58d2e35f20b7c1fd040211f209cc085010235ca088c7710e81038604280771991035e6f680d58d2a3862055c01d10f1026e10181fd01362694100898b03fe265c657801f004a2c64004801107de0fa41f983e118ee319c68d8d150156035c20a80d5139a3434303859b0296038409c816f03aa343c317819d0222274a0b7c20303fa2694100898b03fe265c0f983e102de05c44e3811113a618bc0ec802d0c9e2cbc1a0824b070606be0ad81ad90324b5209cc85d10be477c40c81b507a2056a088c75f13c503861e583cd07d606d206bc20303fa26940ff8997033e27440b98d0e81ab0fbc65783e907c20fcc0128d15003e31dc008800901362c6468d80d50492345c122823f054a092c10181fd134a08044c5813302aa02ac63381ff132e07cc20a89cd0c0e035c4008b2f22e20e0c10381b510ae0f641d3827481af07fc101809b132e2c640558415139a181c1f081fd134a08044c58135138605bc0d7884f254e01f441d89d30c5e0ecc0eb40d5840607f44d28201131604d44e1813307d20fbc1f983e11a2a26ac3278271047603fc4db80e119c102ae10181fd134a08044c5814d139e04dc686409b995e007c0128b19001200441f783e907e60f8463b8d1b1a2a044402180490272035c32686030c0e02ac2c983830592026c32780d502de045419c81ac813731dc024804307d20fbc1f983e11a2a346c0fe8ab501362bd206bc009195e009400f8111027231dc024804307d20fbc1f983e11a2a2c6468d801103fa07fc3cb80d7033e2bd468781770c9d1e5e0048caf004a007c088813918ee01240218b191a360fa41f783f307c2345400881fd03fe035c0cf864f02de343a09ccc770092) (ReplayFast.packedGroup 6 0x5d457586a50d462acc56f83410d4105d603281fd03fe054451981770c06080c4d189f30fb60fa433986690e160b440ba871f0f9a016c47386c10d862b841fb81af15ca094c569833d24fa1a8404a856715bd094e0fe820313460fbc1f48253012a0464024830904262aca129c3e90ce619a41f982a3099e1a1410984110d5d06be0fe8203134607fc51983e907e61c9c4598ad3012a0a8c1028213156601241a0825282eb07f410189a303fe28cc1f48669164a2bbc3e687310e662b94569833d07061a842a0415180ca27cc10181fd03e607fc1f4866902e6189c4ca81510ffa1fac5978a850a1a05d43e587cd0f461c7c35d81af156a1cc453f85fd0b36226469192270b9a14fa0d7c1ff00ca05cc597862703fa05443fe87eb0cd20fa40ba87cd0e3e1f2c3d186bb13e60d142d086770ed2080c0ff8995150a14340f986730cd21aac3b7891511ca17fc2fe8a7b22fe29fa0bac20303fe01940b98995165e2a1428682d103fa05443fe87eb02ea189c4f987db03e6016c3cf86011c561b0c3608a4f14f606bc55a83450b42226c47287ad122a1dba0d7c20303fe265456c8ca90096012453c86a9149105460ff806502e619cc1f981510e3a2a120a8c17500ca05cc33081ff07c21f9c3f2874b02a22ad41d6860115121e2c0d743ad80ca27cc10181ff02e62654286862703e6297a0a8c66107c21f9c10181ff02e6265428682d10fe2189c4f981fd03e60fa43348201154e14f45388151150204d419b8d530b2a1dc43e68d59268a016a0d7c1ff128e0fa433486010bfa2a2453f8aff0f9905d610181ff00ca05cc4ca89f303fa0f3c1d981cd03920ebc1d687fd14ba29c45978aa7150a2ad4286858d00922a94524406580ca19cc1f981750e3a2faa0bac20100ca28440ba8bed0b420d141e681ff1506080c4e481fd15d207cc1f4866907e60b4428681d113d61f2c3e681af02b60e0c1c381a917462cdc9658049163a084c14f41af92ce07f457481ff07661db43fe415b835e1434168889b07b206ac3a992bb037e071c0ad41af85a206ba0e8c2d10b420d141c58607035f07440e581ae8c0f0e2c306850d05a216841a2889b039220ba0bac3cd00ca080450881ff1506080c4e481fd15d21f6c33783ef03e60fa4334893702ea0d0419b833d163a2ecc5d186a5154e2fac3fe850d0c5e181c3e6877b0d5227ac3a58bcf0c1a167c3e84607840228440ff8a8303fa2ba40f9871f0e6a1ccc5f189eb0c0e166c4da43cd80ca259c0fe8ae90fb607fc1f486690fd61fb463787fd081227aa0bac065159624dc0ba8201142207fc5418203139207f457487db03e60fa433483f307b248ec96a875325761944942886f179e21c458e804911d22f8c1e687cd13d61a8c30688e704a62fac102850d0d86046459b8095054521c60328acb126e05d44384acb83fa2ba40ff83b3075a1ff45538bb2926f07fc0328a8303fa2ba41f4866907060e2c5d18acb13d521c61008a11040627240f983d90ca21aa45e74651a576167c35043cd8e3e1cc44f5860d0f6505d610189c9059a0b4458e86a517d501963ed820303fa07cc0ff8a0100ca05c41bf89a902ea191c328864b0b3616542cf85a1160e2c2457a8b0d079a14f43fe883f10a2328c16682d1156e1a9c585485183fa0d043548ab6907f19bc1f781fd127224c43eb874b0ef61c7c39888508a7b19841f087590fcd0f360fe81ff07460ea456d8343954e1ff20bac1fd00ca05c410189a906fe28040f981ff02ea2adc02482cd06820f343fe8b2f16161fc428681ad07462b6c5538b0d25960d04166804903fa07fc1f483f3012a02741fb815f054620fc1028871068506b61a081ac879b28041a0820303fa05c44d4837f03e61fac1d481ac82eb07f40328171040626a450087db03e607fc1f486690a7a05d41e68337068a0cf456d8b0d15aa1a94585850d154e1ff43ea874b0eba2c2431487d7126e23945398acb8e661f323eac1fd03fe05c455387fd040626a4286837f0cde07cc52d931514e62c3c3cf871f1c7a1ecc496892f11f623943ea8ac2954f19841f0875b0fcd05d6032817103fa05d41d283a315962b6c552c23b07e60f8415b44098eda1f320bac06502e2080c0fe89a90ce60fcc0ba82d1081121463d98b0e82eb07cc03281710a7a0dfc96a8819140205d40af454182be22042a08043008e4bd2350c04b02bd14f60fe87f10fde2c2c3528b0c82eb07f403281710ce60fcc0ba87f108131c74585417580ca07f40b88a01040626a40218175008e202c45488d300962bd44a9837f0fb607cc0ff86730cd2328c96a83d911b2206442b815b11021f4c29e8b07081210446f284c50d42295a29ec881040607f433986690c0e21440da8095239e133c2658ce10806023c1f5853d1a3e0c462b1852a80cb280410181fd03e607fc1f48669147e26741d38311154e1f3403287330e6229b454f837b067a166c63381ad149a1a9455182d125aa20640af804b0d522a3a0d6c049059a06b40af406583fe0c445538a01154a0d142d080648f571d343eb406583fe2a943f7866907d21f3438f81fd147e0e9c101899d03e619cc1f986810ede1c7448b8aa305a2328c1be837b14aa0194536476d8f16203a188c1fd03fe28fc1d38203133a2804339838106222a941a285a10f562c643d2879f0b420d143f6866103e6)) (q (ReplayFast.packedGroup 6 0x27240fe8ae900ca1afc3308673037e2fac3718bd10a0e027c3f18813118a045425180d301ba0e2a3f1c203139201940da80f9037e2fac3718bd10352215444041bf8c1a1fb40d482031392080450881fd15d20cfc03286bf03e607fc0e8850d0f5a2b2c6a488ff120223ec3a98ca30fee0cdc58e87830d522a9c5e787fd0b3e18bc46f41b58352080c4e480650dc21bac5f58bd1013e182c0df8855036906fe10189c90a1a0b4403286bf0cc219cc40988c511f606fc251870f01a613741c5c46909ee2f6a0d4c33f00ca0f4c1c381a907162cdc5f786e117d61f8c10189c90a1a019435f81190ea64df23f1cb3700ca1b5c10189c9040228444b387d98092012c58e83f9179d16763db85070b391ebe168850d10211b0e36f8a1a8a7f14344848d48815f07f40ff833f00ca271c3f1811302e612443fe86250fd6080c4d1860313e61c7c0f987310e662b940578ad282270cfc3f189f300ca271c38f86bf040607f40f981ff132a28cc24886270ffa1fac3d787310e6629fc53485fd015f166c19e8d3b0ba2173c691853f0d721b0c46c9227195e02bc44c811302bd1ebe0fe81ff14660ecc3138203132a27cc100805b143618043d78925125a24cc47d87d70e96352454286a50d461f6452447e380ca271c19f81fd03fe12443fe87851a750bde0fe81ff067e01944e384910ffa28fc1d38a010e3e07cc1b08a4b0e6629b419e923b24420bda3e8c1fd03fe2a8c0b88b0a809b07f40ff833f0cc20f843f187fd1402080c10086a50d4601bc41787d1009201344e8482f83fa07fc5268171156d1f6e3b887da8fef01241a081190352328a3edc2031392080450886a50d462c743ecc06f00921f466548ca50f9e326a3d6c33f0f5a2fb207cc33f03fa07fc07c47b387521f5a3d6c1fd03fe2a323c1c33f03fa07fc5d98ad702e629c23b6c08b09111ce603286b70f421cde35b86e50cf91cbe34a8d6e8e4f080c0fe8b0113b6036c5c14711806a471237fc5770a651bf6200867c8df31ae4361c08b096e1222360c6610ce613da350c6730cd20ffc1fd84c48c47080c100826d00cd181e101820108c201a22b3c80919b11506047820303fa0542248c66107c21f92204c6810ee21aaa1e7cd67079b0c9c12143ad8fee11ba1d1c4dd0556267a032c065067f07f40ff81a11a1d094e3f281af835e1e0c3c08b10835f2ffc5744175810e02620a8c2a501fd01960ba81ff00ca05440bf820303fa05e44c88b2f1482143416887f1128a08044f787db07d219cc33481af0f9a2914300838104a61ff43cf83a91c5638d436086fd146e28e419f859b0b3e168451d8a351486104434f920109890cfe0fe820103fe27bc33781f3112e226c4998337068a1f5c5188a430e964c52129c1ff00ca05440bf81fd02f2094c517866907d21f3452283810c0205d41018991165e290428682d10fe208044f787db0cc207cc33983f307c21f9415187a11132237c35d928510261ed436086c3146e0fdc265829f012a084c08c80491451094e0a881fd00ca05fc0bc81ff0cd20fa43e68a45070218040ba820313222cbc520850d05a21fc410089ef0cc207cc1f0833d04a61f9c3a582a311ba226c91583a3067e28c45538a42854707fc0fe820113de16542d08a3d0a7a290a129c06502a205fc0fe81ff02f219a41f487cd165e29043ed87fd0f3e1be471a41af82ea07fc032815102fe080c0fe817913222cbc520850d05a21fc410089ef0fb607cc38f81af148a18041c087b3125e23942cd85950b4228ec51e8a430e6a14f451787fd067a12420d7c71f02ea07fc032815102fe080c0fe817913222cbc520850d0fe208044f781f3035e1ccc39d8a4314760d142d085fd268e23720d7c66907d21f2c0ba81ff00ca05440bf820303fa05e44c88b2f14820b443f8820113de1f6c0f9867307e60f84517837b067a06bc3fe87a307521aec1ec8ca30ea624e43ec86ff145a0aec06981bf012a132c1508a3701420fda0d7c1ff03fa19a41f487cb040626442868945040227bc33081f307c21f9c3c5874b0cfa2bfc3978a3b148617f452f417580ca05440bf81ff03fa05e44a2866107d219a41f086210c4a171c2e18623147a1ff451c87e70fca1d7c0d786bb0cfa1e843e6873905d9054610181fd0ce60fcc0a889a302ea143438e8aea82eb19cc1f9871d00ca27cc0ba8ab50b4207cc0fe81ff02a228cc30182a304a61ff431288e511fe080c4d18aeb0df22b0a129c06513e605d455a81fd03fe054451986030cc207cc1f082530fce1d2c52f4383815e057a129c06502ea2ad40fe81ff02a228cc30189f30c42171c2e1862315ce2b8c2d081fd129a19841f4866907c21f9c3f2874b035e1aec3d0867d0f9a1c7c39b876b24e22b920d7c6610ce613c42bb8e0282eb0a8c0fe815100ca07fc0d7825302ea18843128ae70a7a1ff2151c1fd02a225343ed81ff07d219a43f587ed18de1ff42048aee84a707f40a881ff00ca27cc2cd85950b3e2b945738adf0a7a1ff412986a3158e07f457581af0406268c1f983e10d522acc0248341023220b43a9886f11fe0944388822d0dfe0adc562425383fa080c4d181ff146619cc3348095013e159c57041af83fa080c4d181778a1a142c57586a315bd05d603281fd03fe054451986030406268c4f981f311ca226432b892f10e6477c9138833015e) (q (ReplayFast.packedGroup 6 0xd143f78a8303fa28fc1d3894b00ca07cc96a922b02e21adc1fc4171840207fc02689f9149a2a3c35487ad068a16841f486690f921c7c3b7415b81f205c40ff804d150607f451f83a704062674032866f07de07cc08b875302f606b43d6877b02b6296c4e38a6d18de0dec1ec41ad83fe080c026899d02e2045c3a980f9150607f451f83a7040227e4032866f0cc207cc3f783450b1a0f64098813706fa2a8452a85870dae1b9c37e417b83fe080c026899d02e2045c41489330ea62a0c0fe8a3f074e08044fc833f0e9605ec3d6858d026a04dc0e58a7515421f5c3af87fc82f703e40ff804d150607f451f83a7129601940f9815b02f60f641be8a5503571b5c373867c82f707fc0268a8312960cfc03287f118de1f4435b86db0cf9056e10081ff009a27e419b833d14ea29b455381aa81f305c40ff804d15060cfc0fe8a3f02f60e9c101899d01f206b432286090c0a1f4c54f815b035e1ff43cf81b3039a045c41481b512662b420e6c20103fe27e4101899d0096011c0218a8f25ea06fe2088de4836b056c0ff804d150603e41c087ed03fa28fc1d3820113f2019435f866f07de07cc4158753250a0f643d883450e3e1dec3d641b3835e1e7c0fe81ff067e06b40ad804d01f2181454f86090fa628fc101899d00ca19bc33086730cd2034c0e380dd1ac22a7427c84f702de12bc2a941af83fe07f419f80f9035a18243e9804d129619841f087390fc906b607c81ad02b71df433083e103fa07fc19f80f9009a056c54141ad83fe013454183810fda05c40fe8a3f074e08044fc833f00ca1afc33783ef03e61ed4492892f126224cc6518337068a0cf453a87ad14da2a9c3fe862f0fae23943a5859b15e61dea0b8c1ff009a2a0c0fe8a3f074e08044fc8203133a0cfc03286bf03e6195432685070a1a1f4c3e886e30dbe03e452c81710f6a24c46518341068a293435287ac82e30cfc33081fd03fe0f843be815b8f0204563f287fc809b0cfc0ad811502e20d8c0264171840607f419f815b02e226a403281ff0fe21fb43e88b0f0dbe1b8457c80cd013e319208ac20303fa0cfc0ad81711352019433081ff07c20b2416883f70fa21b4c37081150f421f9208ac20303fa0cfc0ad817113520b443e8806503fe0b241fb86e315f2027c3708a7301f2280435f81af11ce24bc42b927c809b07f419f815b02e20dfc50081f303fe0fa4334804d0c8e192c2ca859b0b42167c5848b070f5a2bd429e88510ffa328c41f877d14961cc43e4404d83fa0cfc0ad81711402019435f81ff022a0cdc1a2833d15b61eb456a8aa70ffa06ac07c8a730f3e292c473892f124a24cc0d6862916121d7402687d50fa106b610181fd067e056c0b889a903e6239428687d70fa21d2c02641ab80ca0fa433487330353273c3e44115840607f419f815b02e226a41bf8a0100ca1afc0f981ff0ff648ec1ec88c511f619440d481ad022a06ac44d8a730c161f4c36f87af0fa106ae19f815b02e207f455b8af500ca1afc0d5870f0d4e1f420d5c64501a607f419f815b02e2254c10189a900ca1afc33081ff0ce60f842708b0109ee13e423486b9086a2c2431487fd0fca1e8439b8af9013e128a08ac1f302b60dfc91d81a9194624c43fd8813040607f419f81711352019435f866103fe0f840d581150c8a027404f83f70fa61bac07c87b50efa094a0d4c20303fa0cfc0ad817113520dfc03286bf03fe141c28687d30fa21b7c37180f907ee02740d9415b867e019410181fd03e607fc1008ae9142227240d481b5037e0e2c3d687ef0b4207344e384910ffa0ecc0ad83d517d506ae3fd889b102606ac08a41cd840228441c587ad0b421fbc0df81a9040627240fe8ae912ce0cfc03281f307d219a41eb8beb03a20b44286815b17de07340e487c90b1a1adc3ec43d783fa2ba44b3833f00ca19840ff83e107ae0ecc3fe860da4161f921ebc20114220e2c3d685a1037e06d40d48203139201940f983d58fde1afc479876f17de245c3708ca305922cda1c5c1bf036a06a410189c90402284419f80650d7e07cc565838b18d61ebc5f586a50d462c74037804919410e2e19f8acb037e06d40d482031392080450881fd15d2019435f81f303fe271c24887fd0fd60e2c5f582d102b6328c325859b12622f8c3db873117dd0e2e0fe81ff067e01944e384910fb61ff20dfc1b50352080c4e48201142207f4574833f00ca1afc0f981ff07ae0cdc1a2833d0f061eb45d18aa70ffa18bc0df87330e6a03e45f1860d0b361edc315892f013a027c4728b370fa614343718bea837f080450883450f5a0d0458e83d512ce01941f486690d4a482c5f587c9037e03e20dac96700ca0fa4334871f036a2fbc146d20b0f9106d63f187ad0e422f8c3918ba3040228441a2838b040627240da8b37013a0b2438f81a900ca1afc33783ef07d219a4184855b040a10441468bcf0ca222123f1c203139206d459b82c9037e2fac3f681a90402284419f81f315961a943518b1d179e0d0432883d88717080c4e481b5166e0b240df8beb013a080450881ff17a203341c587ad0d4a1a8c5948b1c8717080c4e48507036a2cdc04e82c90e3e19bc1f783e90cd21c8c3908ba317c60c242ad8205080648920dac71f040627241f783e9036a03e41c582cd05a22c745f586a50f5a1c8c94b8ba2871706d407c860d0406) (ReplayFast.packedGroup 6 0x7f456f8203134616843f7804901f22aca021c06501b2271c19f804d13e6080c0fe81ff132a28cc0be805b0096011c0218a79022a17fc2fe85bf14f64bd40df8a7e822b013419f81fd03fe28cc101899513e6019406c89c709221ff41d986270e3e02bc1a285a10fde07cc08a8119122a245c4728ca30a0e143453d8a850dc61b7c52c41198b42045e3a6876a822b07fc1018995067e01344f9805b009629e40248a4905a21a9c542405b83fa07fc19f806501b2271c24887fd009a28cc3138203132a1c7c05789f3068a16843f786bf03e6045408b8a8502320f4c1648a4f0dc61b8453d859d00b504660ff81f313e6080c4ca81fd1466189c08b8a850766056c28381710d8629ea08bc2d10a1a056a08ac33f00ca03644e3804d0b7e34ea06cc20303fe013419f80d902e626544f98065023218042ff805b14f61b5408a804902ee292208ac065067e013406c817303fe080c4ca8115150a1afc08b80d301b6214c52e417783fe251c101899500960fe453c4117840607fc4ca850d05a2045c3a9937e8233080c0ff804d067e03640b98995022a2a1431380af13e616843f780650d7e07cc29f411583fe013419f80d902e6189c05789f30b421fbc032866103fa07cc1f0817b02ee29240d4865711ca20cc4978181149e046453d86df035e045402d418182f607fc35f83ef07d21b8402d88db252e29a208cc20303fe265416480a10232012c0c041af82f61afc0ff86e30dbe29643da805a8353013419f80d902e607fc0bb8a490406265428581818d4e29e20bbc065067e01340b9817b040607fc4ca8627015e27cc1a285a10fde19840fe81f307c205dc2838a7b0dbe016c0c081158efa1dfc08a418182e607fc101899503e627cc313817b02ee141c53d86df00b61b8c52c8049059a1afc0b887b5039224ac40c815c82f707fc30085ff00b61b7c53d417780920b340adc15b0cae20cc08b4171840607fc4ca86bf03e619342838a7b0dc61b7c52c805b194624c43da40d9815e0cfc02689f3068a0194337820303fa07fc33489a314660364559804902f61ff40bb81710a0e14345708aeb0dc61b7c1fb879f070e027466e88930982156c572417b83fa03645598203134602bc026833f00ca19841f0817b0a0e14345708aeb0fca1b4436f87a082f727cc0fe8203134601240ff8a330c0625341a285a10fde1afc0f983e90cd20e0c49886570b92239c146805a81b301340fe81ff1466180c10189a3015e0cfc4f983450b421fbc03286bf03e603643fe862502b203e456f4177867e01340fe81ff0ffa05c43128a330c0602bc4f985a10fde019435f81f307d219a4472892f11ce06a402d417187d219a43be87c9143503e60fe8203134607cc35380f882b3012c28581138706195a06cc1fd129a036403240f98a7e2baa06cc66107c21832057c04d067e019435f820303fa07cc0ff820101b205cc3018179134627f457680af0d521a9456f817715d6167c3f88d4911fe194447283370c4a0d0c3c140af809a0cfc06c817303fa05e4576806503fe2acc07c89c7092202bc3fe8a1b1a7503e619f804d01b205e410081fd02e627f410189a300920b34576894d00ca1afc0ff817701f2046404a809d013e0fdc57086d908f903e60fe8203134619bc0bb820113fa01241668669105a1d4c40c88af11fe23a43898ae515d61a8c56f859f12c50366026833f00ca1afc10181ff02f6044c0b880d901f227cc4ca8159030214342858a850d4629e20c0c20303fe26545248049059a060408b4159840607fc4ca8a4900920d040fe8a330d7e034c0e380dd14fa06bc5428d4911fe4aec0ac41af8cc2080c33982010d4601bc27c8c7b035b160421d4181840607fc4ca8a4900920b340fe8a330c4e19bc0f98669040220b43a98833115e23fc3898a850d4601bc53c8c630b3e112432b84030bfa156c53f40f9809a05c43a5833f040607f40ff820102fe26444f781ad14520d04166804901f22904351806f146a326c2cf850b030221cc12881af022e20b440c815e835f08b40fe81ff07e60f8406982ad057a28b20c0c1ff040607f44c8850b040227bc2cf86610ce61d4c4478117088e034c21584df09f228e207cc1fd040207fc19f804d02fe27bc10189910092019435f8d4911ea23fc49980f905461ff43c287b281f34aec1a0815e81b30cfc026817b00ca1afc07c86a90302080c0fe81f303fe27cc4ca8a33150a29e40be86270fe20b442868d490b3e012c47f8753111e239408b8119089217fc2fe80d9003614220c0c04d067e019435f820303fa07cc0ff8201030205fc4c889ef148228d43f882d10a1a35242cf804b11fe23ec3a9888f022e046422384490072006c40588a9035a237c2ff931a835b013419f81fd03fe189431087fd0a7a28f20bdc1fd03fe2ad40bf8a4282e3013433783ef02261dea07cc1ff01f21a9454340f9809a0cfc0fe81ff02fe1a94521404d80ca013407c833f03fe2a0c101899d05a21f441648a550dba1b4c4a5867c82b7071c0e792a902b903e60fe81ff009a03e40698a3f0406267406d885314c903e607c81ff009a2a0c19f81fd147e0e9c10089f903e60fa4334815b0efa0d843e4871f09221ff43f582f70f5a16841a2934725a9056e0ff804d15060cfc1ae820103fe01344fc80f9040626740ad8049149a012c54786a90f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17348f5835f8a760d7a3ecc0391426135c460926c8faf007400d8f008fab208443347d380f214223e8c53b085d1ede00d8ed28f6b0a2413d47b3803201dc14291748f631a5479947af8c8207b2054c49d051602a23d6c2c311291eae00c8fd0886301d4405442f886210bc54947918a76407a3c2cce304a221d44804783803a3f3a3c0c2a522e517f63d285fc8eff0a1c433887d0edf465c8ca476b90fa09ea3afc87d03ed1d4e01c8a128e9b046c06344b58a7612d239cc0690e6f019c21f8245155d1cc61988240874f00f42b183a68e571104248c53b09221032391c5cd01060bda390c0830b9a0e2c4db471f8ac627fa07cc0f900d51c4e32c866509e11c3e0b280668e1b0b5c02e46fda0061bae34990068dcf005473346e1855209e236fc0811f911b7629d90048db71a547fb46d58a76408a367c3c303d91b167e986c38d2a3f62351ca1f26411a7e9a088a282cb05940b385b300d519c62d185528cdb196433185848cbf031c065861d24a9195626180628ca318cc9bd464d90ce192e0c9918f23b224d214dcacf04c608fc12081190535192699a840c8c8f15e421d46218c423dfa322c08b068a018c27184868c571a6c34b8fac8c53124c7314129825213da312c2df05ca032a311c4e9068918863498f7c8c1b0e5414f4609850e02048ba460583fe080c0634603807a201a300c32704790b460fa82d08bff1e9c3c345fd84221b3c47188648b930ca493745c78d3a3e3a2dfd24515e116f6335858a8b3f0f143b144ab876a01721a2c4ab068916761318240873703241cd80ca8b1b0ed42c6445788ae10ea2cdc79107261f222cac48b139619b218dc31b10fe09022c6c3b7048515c604481a28ab3196432d855a8aaf1994335855a8a7f0d2c0b3453d8a5e14f4299429b886a0a6c21a92f10d6514f6307855a8a4f15ac22a843a8a0f0f143f2429b85b21aca149c29b05260172280c6991ea913869b886b2896b1b1420644a38d2a3e8a250c5cd08dd124645291af14a111ee19282ee88931a7c3b2442d864e0bba20ac8d31152149c216840c88271a6c7d6441180760e2a1fac3f51ef90fde34b8faa87eb1a547ba43eb86b60bc21ecc4550ae210ea1ebc6971ea10f5634b8f9287671a4c7bf43a98c1e185c24443a78716234c48c438b8106202a1c4c5cd15e10e1e2b6852e870719e435a43818d323dfa1bec5eb02f219c424543638c1e018a1b0c45908750d762e6808323410d662ac86630aad0d1625a8062818b0314395433f8b6e0cfa1a1c9c509150cfe2468488819f069c13f80ce867b123421f92f485ef233c29442d18fd62a52166c3b516050b2603f87f4858f01f44e642bd8c16263a156c089058d0a8e0108622851b020c43042538d1e1fa2111c9dd090d07ee03b933883e700640fd41d18692088a0e7c4af10b907360099272837f007c2de41b58d72283a0d9c68f135506be01c8aaa8357117c4c541a9811e0faa0c0c34b08f505f631884a082f70b4c1fa41798d76197a0bbc6850e190136345804c82930efc0a44173811e10520b8c68b160905761e38abe82b71c04512415987f6277a08cc5a70a01045e3448388822b0d6420941138d224de207cc35502cd03661988242815f0ca417740658c261f2202dc2d3056901360128299044d01260ae8313258a20e2023c6350fc9010e33081fd03fe0f84032833f00921ff402187e50d6e1e82021c1fd03fe0cfc02487fd009a010c0bf817900ca016c02385c70c921914057820113de0d141018991128a1fbc35f81f309221adc39b867d146e1b9c1fb80a1094623241b180d880b71df42484047867e010c1b181fd03fe0cfc02487fd015e01340218179040205fc4f785a1128a1fbc032866107c2016c07c83f706fa011c30085ff148a28dc39b87e4808f24c435f81fd03e607fc32b87b5008e291207cc1ff040607f44c881f301f2195c283850d146e1b8c52040f983fa07fc07c405b815e0cfc026804302f207f410081ff02fe27bc1a2820313221fbc03281f301b20fdc02d80f98c0217fc52286eb146d016e19f81ff03fa0134021817f03e602bc3f781790406264410089ef068a03641fb894500ca016c0d58a4481b30df41648ca280b702bc19f804d008605e40fe820103fe05fc4f783450b42080c4c887ef00ca1afc0f983810f6a328c49782d10592239452083f70a0e1b8c51b4049815e0cfc026804302f207f410081ff02fe27bc1a285a1040626443f780650d7e07cc3c2862507520124522860107021ed4497893111ca328c283850d059228dc52086e307ed012602183a9009a02bc19f817903fa08040ff817f13de0d1410189910fde019435f81f3009217fc51b86df0dd629041fb837d0f5d0126032833f009a010c0bc817f008e0ea43128785015e07f410081ff13de16843f781f3112e24cc3d5404783fe080c0fe89910a0e143451b86df1481010e05787ef009a0cfc032820303fa07cc0ff89f30b420d1406c89c7008605cc30189a309221ff43128159009a07f40ff833f00ca03644e3804302e612443fe86250406268c301871f015e27cc2d087ef03e6011c28388e5122a045a023c04d067e010c0b981fd03fe019406c89c709221ff431282031346180c05789f3068a16843f786bf15c2011c02486e307ee0e1c04e888c809307f410189a303e62bac2868112808f) (ReplayFast.packedGroup 6 0x54a5bac3270ecd28661798a1905e12dce7ee8b71a5ee3f8a5b6c35102952d9e2c485870b4a10e25b2c3bf05e51ebe07f87af02052d8e30d925496c30b940954b5f83da0412129c25305e12d761de82d900b905ee12d8685044a05ec9974b5b82d6052a5acc6f10dda0e7430c87c88b2b168c2ca4b578c1e14b43384b558c1e168c3188062843f087c91b4b5380f212542374b51868e0d343a0421f8852087c2984b4d8c66018a5a3c63909ed229e91b84250b46229a5a2c45325b21aaa5a1c2a7055643925a0c5cf105d2cf6142875e967714ec19f40c1818225ba2edc0890bb5122e045848a94af0ffc52b437d8d760df2575c68515d50446340811095431a0455047ab80361eaa0e7c6b9039d065e011819690e302444384b37803e4a623f4c7e903492cd634b8e5c96671a5c7544b318d263aa241bc681106d2cbe07585b706b62cb60e281a496531a5c76543a7803a0e9a592c3fd22c12c7e35b8b1d8d0e205258cc7b90f352c462678484961f1a4c7a84b0d9fa600847344b0b88b21ac2584c51d26911c7e26b871e960f1a547374b058d32429a581cb030d022c1248bc685122d2c1641f867f16072b3c1b0845904c618e435885a70b0d2c061ff86bb101d2be634b8eba95eb1a4c86e4af38d2e4572577d17725b92bb6136802104512bae005891695d31a5c88f433f91a622a419f4ae78a764042572c3ff25692b8e4b38f5695c313ac21c4343811e0d0a56fc7b924312a4e2b08a9295b74484349911e9527007454948718d7621c256cc69521b92b5e869869321ad2b5689c869322652b4e403877e95a32aac7ef4acb865a0acc1214ac78a322aca283c2430ec61d9431d8506958b09143574abf8d3229fa55bc5cb0926211255ac6b115670b8c38e4aab8d2e400a553c5b70df110be2178722954b1a548774aa38d2a3f9a218c01b08612a863b8873e8a0702042814a9fa2622a76349912c952b1a5c34d9134951f417c349905a951b44ec34991369513447c34b90cc950f448446f9130950b3e5c34a8fac95071a6434990029503401c53fc695204929f634d869d200d29ee7ef86991fd529e63dc86ec94eb14ec4ef4a738c761f82538c6b90cf929b63e7874294d700d4534c07f100d299634b90ba94bf4b448534a5d8d2643ba52dd0b90d2642da52cc2ab14ab01f446a4a51806a01fc50d4a4f8d263f62480c7b91202271a526c7b90e8d292e34d9020949313a421e4a458d2e455a521c4951e710db60e3836c94831a6c4a34a3fa5ce3faa51ec25b044d28ee836869320dd28d634b8eae946700ec50d4a31810601ec7cc4a2f802e479a516c6971d6528a60e38188944b173491f84a0942f173450949df93be285a511c53b1055287e24a84069437172c509c80b14251fe61b08acf0b9602142ae84d10ff1284e93288c124b1192629d864894231a5c7f647fd8ee21ff2507c69722992806042847093fb1a5c8a149f980621c8a4f9c80d0b7d12d62e784b493df172c4e1c07f138527ae2e690e093bf172c26892e893bb1f9c3cd49db850e2746106823104f1273e1548287010209e24e6c24326de0f6c1ee858d078a0bb43b1877106111d3e040874e939318ec3f249c5901a21a4040876e924b22a4460892492571a5c89f4909921224ac84b49b78ee224c43a086190aa526d67a889ab8d263d524d4c2f522f1268e809899f8d363f824cec69320552656275843c931f1a4c7de498b8d2640624b3c07b006a071c0a0c14110091d563aa878892c71a4c813494d8d26403a4a5c6972291251e34b9024915f0214457475f80fa1d7a4a2c7a50f0d20be03d8035038e20bc40248378ee21d843c58740902320443b045fd85ea17f20a0c837028124e63498fea90a7214c99749378aca499205fc701017d24ce34990b292631dc43a2492f8d2e403a496c7710ec123de229871c8bb70d1403185db090902fe47b8c2f04b202fc120822905a60ef4589805c92571a6c84149258926020c9854917a65e096c1148a23044d24560428e6292131a5c34990848ffb1d943b087fd087924063cd88fb87761f9a183c307045523ce26e926c8bb31aec2ec48e98f4a06ca44ac4dd1129239e040916700762022472c697224d237e2e6808309261a7a46ed0650d2e40fa3afc0370ebd236e3498fda91b30a9c58f48c9887e14d420648c5a3a21b32459c4951e61195625d8654915f224c3bf48a5850e09e244ec6972031226613f87f0912f1a4c80d489585562c7a449c4930c952216155827c910313bc273806290ff15f4277843c90e710fc5b7469f8d3e103a2dfc5cd11a6230448c855d0b7d21c62f8848885370d84340829a8f031e04121486f80ea3b1a3b7c2870edd218634b909e90bb00bc727475f900e1d7a42bc6971e4920ce24988328c8b0a1c42a45e5823603222ecc48b0bca17643224855806a0aac9a748518d2e3f2241fc29b06c120e634b8fce90670214203482f90920622416c6972045188e22c8b6e8917122c3118488867f0cfc207434382e60d0a415c8d311521922414cfcf0d2e3f6219fc33f0a51206601a8a12902700d436348118eca1ff61e0889c8ff711542b7843a88af15bc22b434394d613ac1a147f7810617348c644a1810612823edc4930fb51fd604184d70ea626da3f8c48d01751fae26881068fd305743d147e38cfe1a0480f47db8106)) (q (ReplayFast.packedGroup 6 0xfc404d8709178d1b5e1f886d701361c241f886d707d20fcc5e3800d02df021c0b7470987d20fcc1fe933d02dd1b5e33081fd03fe19a410385f30b3302340cf452da386348a26ac6991a690fe62b185691c3d0fc604d885301610ce6194814a861b123442240f7861a37a407b8df4861b135c26f8e08816302c419c427583fa07fc53180db1471081e33083e90cd20f8410340b1816234aa104c08d01fd02c61fe809b0cc20fa433483f307c208240588087011a0a840cd86b7040f0ddc2fc8042816302c4103420981620fcc1f082b7040607f407f82078d2e33b2058c3f307c20adc330867301a613dc058820711ae09d4021820906ea135213ac6610cd217d458b830d24dd081e05886610ce6034c27b88d70cc219cc06984f701620fc45e682ab040e09fc33485f300860e8c1ad8439089e09d443e88070d2e1a846d5416fa4160a82058c67307fa026c0b780b126921b4c0cd416f8cc219cc06984f707e60f8415b81fd040205bc0a5830d05e20fe410484d506ea1a5c6d98db70b96372a26ac6971b6636dc2e68d6687f3198433485f506ea17ca186c2ab01a6081c13f827910fa463c1748697008636cc2db883081630f8433087e7055619cc06984f707e60adc04d866f07de07f41008333061a281c5648b8b16d204d46ae8751170e4cfc3bd409b840607fc1f483f3053e0a74058809b07f61a2401384d501910c361f783e10666080c0fe84dd0e12383c1868b6a813702c41f983e9053a0a7c10181ff07f2026c064800d09ab022490280c28413080c0fe89bb0e4d03de26a84dd19e5026e0058599012e348c1fc800b07e60fa414e801f001216642db827f053e08240088c77012a19840fe81ff0ce619a407b809b0cfa482c36b80c3033a0d6c59384f7087a17cc2db852d0aee1d1c17a827b10fa21dc8c7886308e22efc1088d9e977f1a4c26e8d04964f080c0fe810101fe244626882a52385026e004866f0cc2080c0fe867308ce13c404d8101088233cc6fa82ab09ba1b66488827881ef0fe400583f307d20a7400f8599053e19bc33083ef0ce619a418480f70cfa482c36985f30a7a15dc216846704e21aba07bc3ef07e60fa414e83f9001209fc14f82090cde07f40ff877b0db2030c0ce835b0dd21b4c356824501ee344a374c00b0cf91b661f983e9053e002c905459987e60fa414f829d24160e8a1fcc3f307d219fc14f420981620fcc1f4829d053e09fc6e982090012003404480871ad6030c67886b707f2010c1ad85990b9a375c298867d0cde19a4343855a8b3309fc042827b10fa463c678847109ba37721fcc6b71ad6374c2db867f1b1a080c1008599002a321c03483f900cd16663fa88151b9d08266e98085040607f40ff80c9001619fc33e86b70746030c6ee85b7033a0d6c13d887d231e11c426884dd17a5030e33086690bf20e8a058c3f307d20a7414f827f091a2f2436c86e9018602c42608d8d179e321c00a8bbf1b56092440a8dd3164e0d6c02182f10b6e0bd48cc859904112c9e6e78dd3040607f459384d109ae2f4e0808cf0977f2f241f983e9053e0a742608d8d01862f3c6438015083a2efa5e7c20304022f3c5e8c26300cd2f3e6d58203040201a422c869d1b9d2efe5e4827f091a0fa41f9829f053a13046a28dd3005e02144058807118221f45df4bcd806e00d46a04aef80622bba2c9c69d0b252f261f983e903ee0a7433486730806131c1ff82a10db2066a350c01b195d07de0fb80b105321a84061800e8747010c337866103fa0fa433983e107452f0e6db8e191a9e239c6bb4ac5802e31da1d1c2ad06ed07de05880c303ee12341f483f3053e12dc37486e3158907de201827f091a19cc3348469098a131c14c86d90dd202c40fb881517860e8c5e3c661040607f433984f102012f0e40a84690cc219cc1f983e109e2026410382bb047e09148ca886710ca463c8b88bbfa33209ec2db835b008507de3348673080611a426380b10186131414c848d03ed1ce68cf939883ef080c0fe83f307c20adc07f827f07461ce40fb43a39b3e0e8c67541f788d2081c5df83a31936370496e91b303ed2efe67f8c7519da0aa495792dc8e7309fc39c4ac584fe365439c8d9523fe323c201866f0ce6119c6f48441158a2aba39cc20304021ce247ec8d1231e23f25dec3bb06ed2eee30b855497731a0c3584bb78c72161a5dac4950d3d2d961dc8b6485bb1a1413382dc97672e8c0b34bb193d201ba5d7c6350a652eb629985310b4618e42c547cd864e2ea23e3c7c70f9a175430c85309757162c29e4ba984820b541214ba784ba2836158823e8f971f1c5068b8d0f952e963f38add0c7614ca5d1c5a90b5e14ba10bc2e1025d084e10982170e8d2e86342929a973f168c30c8062973b1adc9784b9b8112022c2fc4b99877a0edc17941eb877e053c0f54b9787321f2258dc3ff16351c361de870c972b1a441134b938cfe1ac25b0c52116c1094e181825285bb0b741134b918c361552576c68515d92e3e1cb81c2971b152429844ab868e12aa5c4c2b125052e163dc86b7138e1e7431a860f0be92316462827897070a446a64a2980f628a2510c31f064a07b24f5c029144116562ca90e92102174486d45958b2a173c2e5907e8b2b27ac84343a9875216525bfc61108e617e25bec68b0ddd2dee181868f04492de62bd8b778652) (q (ReplayFast.packedGroup 6 0x75204ec1ff040202744fb413b813626e40fe81ff1a1e348c04681911a4a067c0ce85b706b6486c39c82090276107206fcce11a4626e401a809b179e23049cc919909a216dc06f8043054a0d6c46a409d84060804502809d1319107610181fd03fe107451b809d134d107610181fd03fe028c0508990800b001420e809b1a4610c44608075040607f424a8b53273216dc268804306b6235415280df020a338220ec005137205b40a883ef040607fc1f483f307c2107404d8139019a33242529211138a109c65549c582da04e44009171199209ec1438cd10412173466689af8802482a329c68715bd1296400917104fa0a9440588c1040607fc06681510cde07f433484a51956082408285b70b9a134466686530a6233443458adf0ab512964dc8427912a335220ec00506b6010c04b880b118205440b6841d0b6e080c0ff809b019a33248cc849324163342002c15113720fbc10181ff07d200ec01e802f01360334213800506b6129465e8cc518e21c044e282f1163e0c22252c35b03fa07fc24a89af02da010c20e89b9005e0a141448a91094a482c64a4a91937200ec9058dba894b1c049058d9a884f080c0ff809b019a26e4017803b040233246478db30e02365414281d50266109a002c20303fe026c06689b9005e00ec00284a5197a320c24a8739050a3624531c0211741129610181ff02a228ac04d80cd0cde07f43348a6301fe04045e382a509a2129424a849319a2470c58f85b70b9a33342ad8530894b0a9400284a494c7026c00488d7040607fc04d80cd137200bc0028a6318e231fc24a82850e71298e004820304022f424e2c20303fe026c06683ef07d20fcc1f08cd1242227144924a2b937200d467049d5805e00d463a49a1892a348a3e4c5d1105d16661bb83388a831a4c682442783362622104c20303fa202c46a88c1054a11c4268810483ab080c0fe81ff157a28ac04f89a082a3346c0ea854102a2109c6918207013601dc24a859927321b044608209101a4bba2ccc077040607f42688ce10b3204142db82a5237e2d4a39cc9b903fa080413d8a05157a2efc43e46c1840607fc4ea8b3f013a2a42104c207040607f410486c0884f054404d8541003601dc0ea89b9006a2e6c15282a701be134421384950e71109e6d9823f048a109c9978d94884f01dc142931103e5066e0ff820113e2027c50241518a82006c03b81d51372109c5a4854102a2109c1ff809507d219a41f983e105762c8c35c89bf03361f2414e8a62964702541f483f3054233ec144849d16452e6e03b801b13722d2601a88d4922337b44eb8d6e884f0a940a885410cc20f843f28d2b05560aa46848ced04860c9c68287cf265e025410181ff07d20fcc14e8ceb084e0a145a441518a82075410181fd011e05440b9801b00ee26e413e887d10ee218c4888807145e0f4464587011bea364434982851bf6084419382f505dd244603b801b17a915060ea89b903fa07fc5e98bcd173632ac4888cc5007a2f5c047854111aa025c040819f19692f5e4888207011a2f1a5eac9b9007a2352488c20303fa05cc1038cc9011a166408080ff0b6e24425cdcbd31372198410181ff0cd203341d18b9b04fe026c04b89b30ed605cc63a928f04f51dae1d1809713721dac68f4bd38cc2080c0ff8669002232bc1d18b9b01912f364dc803500fa075410181ff179a033413f91f2979b01f44dc8035100e21f413e82ab19a90756330866906b6010c0ea8b9b195e0d6c0218339179a275c50385b71a36006c6918b53118233845e7c81313712f365e78d0e87a326e401d803d1b5d07561ad82f303fa07fc0ce81d5179a0c9c1e88bcf86ce34ea0c2c035038e06125e6cd6706ce372a0eac35b03fa07fc0ce81d51a7517ce1548d7c83ab0d9c0ea4339808619840fe81ff0cd217dc19c85f2977f04cc403476b8c061daa5c5c6b90de92e1e43e88ef02d21bee37d86cc96d70a1413c4a618072201a4d9c01f14c226ca5b4c00d00161812593c6730cd2132c26386b722bd2bde35b83fb23e902d6122843f0169275e0fe81ff13ad298e33f86f494c32f2430241f7804a07da503c1fd03fe281a51ec5ed0b3128e601381ff04062434348809b0455281e046819c93af17b4048819e937700cc40549b982de3432494c07912511076330866907fe10042fa416f82de34d420e83ef07d20fcc1f0869b1a2d26ce10181ff003e03221c4c4dd071116660fe81ff0b31181e0118606935b13dc06f499b8026201a4ccc3f307d20fbc1f08d1681cb266c4d980a313ad037e10181fd03fe03944dc80df1646027453040df81b6037c57b49938d2e1a6c71841d98cde19cc21581d883ef080c0ff860503ee03220ecc46703b1235e3428a3c90a7026c06647278e4e31da422c4af13b11c9e0098cae8837106c2984709802a09248bc46d789ee4b821f8c44f1a310ce6048819c84eb113c0d6416f83fa080419c40e5840607f40b7827507e2028c4d080e513590fc610181fd03fe264c072899084eb07f40ff80a101ba027c515416f8162027c13a40b1840607fc4d880a31331026e058816f01360c9c9b3416f840607f40ff83f102de081c04680ff020206740cf82a509a20d6c2db91c303fa07fc1f8816f040e02340cf80970b6e06741ad820301fe0a94707901514da38220b7c6d708020fc41f483f302de) (ReplayFast.packedGroup 6 0x5442db83e10cc21f944dc80c3008602340b78661147a19bc10181fd0352161404b804b07e60f8407f82b716ea0fe407080d482a3010c0fe81ff033d025e02181fd03fe01c404b819e8187030c0a88d1e82e71a4459c4151a57e0012061c1510186010c0b6817d02a2244400281ff04062434427820682a305f400281ff040624340b9864f0402065c0a8804313ae012c9328d24840f012c93241f780964994648417d809626e40ba817d1bd233cc01a807f1016230407b847082fb001433086730dad05e6227842082eb010c046820303fa03fc152810109a2281c1ad852c8187030c002413d8d1212bc22680090849030e30380c28273135c9364043808604e426a40439a3e04e4002813d005205d4021800502de4af40be83f082eb00141fd813d0d2219f409c866f07de19cc1f98175144e0c0c3bd844f02261aac368871c82eb0fa41f0837714ae026a09ec66102de19bc09c813d0b0e07da09ec00507d20f8409e82ad06ee081c021847f25c104f6002813d0a62152c8db83ef0cde04e43bd80050ce60fcc33b86b70e3a46b209ec00507de0fa42f582ad0cee1e6417883090a960fc42278027164e108209cc139027a092c09c800507de0fa4156817502f20ce418441798cee4be42a585310f321e340bc82f282eb19841258139041219cc278842d02e90ce609c800504961984104867309e2026c01488d702eb164c0ba42ada36e00120bac20303fa0fcc1f082b7020a05d467642098cc219cc2f586bb10b214c42bb82090906154427c4209800a106452b4139849600141d182091afa1cbc10486610cd217d4021813906b626e40258005040608040cb8c7d005e235415285f3079d08264dc824b009600140b7866f0cc2080c334820104120f342fa8e030086020c1ad8bc3064e0ce42c2819704860ab464843cd84960e8c0024209800a092c10483a38d7646da104c24b0cc219a42fa813900860d6c0258005137205bc3378661040608041048e0911ce36cc19383390b0a065c1218c8f055b0a9401788d48413010c1ad804b000a26e433082030ce608042e682ad09a213c427b819723860824152803b005e0f3464142ad808600140b7866f0cc2080c0fe83f307c20ab408282b706724b842c24339800a2dd43ca91b6855b26e4021835b0096173441783f307c20aec67f88e7079a33b2125c3e907c216641f483e104960ddc021424b87d20f84125832724ed092e330824b0cd217e44cc8593000a0fec33e857708fe4752151c4af0d721bb2125c683000907de95e8004818726e401e802f1915012e02586070009012e63b804b07de0fa41f983e1002a3452025c04b000a00440ff8203121a026c302808719c2012c008800503fe080c486809b0c0a021c91786610ce60fcc1f080c303ee0ad427b817483ef012c008800503fe080c486809b11ad076669184dd1a5505e63ae873e82eb26e40fe8db31ace370426e81c705562b22061c0050186012c10181ff0022243404d8605245e021c4dc866103fa19cc1f983e1045a0ad44c984f7054e04f407b8ac9038e343a09ec005027715dc95e40c3800a07fc101804b121a004404d86610d22089c9178a390cd217d402182e90cde0c0c2aa9237018605bc2c286a90eca135468f40c3889e0012025c0050096030c00c80130c0e31fa061c04b000a32e400a860718e1012e1518726800b030c025809113ae001468d848d03fa07fc9318339033e0d6c04b8473027612dc4d981f702ea054456292f5087e10e468f84410ed632541438c7e8277030c09d83ff08fa001209dc0c3000a19cc33486bb0d7211e41d184ce8097030c1ff8005009612dc35c847c8097343c68d80c30cd219cc00284cf011626cc562813b02e605440bc848d25ea10fc3ff88351002478c4dc81d919c2071c21c813d09a2012c073413d887e26e4998813c83b300140618d1b0ce619a4267808b136631da09dc0c3000a346c5e486730cd207642678095011626cc09d860483b3030c0eac6b90cfe1e5a0bccd0f00f601d403880c3000a346c5e48caf19c226cc3028173027731dc0ec8d1e8187030c04b813b0271030e0bc86690ce6001426380c31a362f245b4920b098905e633481fd03fe19cc00284c7011204ec0ce926306b616dc2468d3b1a46466445e88c1123e20343c4827d0e0a34aa0a8c9d5137104ee002866f0cc207f43398669055a131a051c0a31311037e10181ff040202744f880a1130d035e0518186800b346c00280d70d42080c0ff885281af001400d8011040607fc47c8cae800b001406b83f307d2037c04a89b90276071c0c8829d05421a2c52b81508277054400288711a1d035e06f8151000a21c44dc83ef07d20fcc1f080d719ce023c0b9855100ee05e46b785b726aa158c07040d7800a035c0478ce081af05440028179027633e40b980d6827700141f983e1027605cc15d8cff0d2e33b412183270a8104ee00289b902a21aec244817902de19bc3308585027615942b18dfb1bea092c5ba83270ccd04ee00281510d7612242db80df00ea26e410181fd01c233cc2959265119a00bc1e8917101fe322c38082a51b220a1466c40e1807a499206fccaf000a0fcc04581f7040607fc06683e9053e054433f8a56800b001410181ff01360334657400581be268400240df812a0382002c00502a204ec06f4191883a)))) (q (q (ReplayFast.packedGroup 6 0xd8e3468362946f00549464a2b9f7e3ee429d8fb28bef120c24380910bed289e004806881e70ff41ff80f309e5281e02b8bf081830e5c0604a05805208224fbc3251391161632e866b0b09129e253806293eb1a1c52649f1801218cc31b810693af1dc433b84090d620b8c13849d58d6e2c624e4c2ef1323264417949c58bbe197432c86c10a661ae431c8b109383152c29849b989c64b8a4d9c7650ec60eec4e44991871a16345d48990935b0fb495886770a5a0b8c35849a7811e07f24d0c5330a6226662b9854700c5264e24989c108dd2646589805c931b0c9c93749898a22147c0804987a46e102428c81d2922f0c2c4b3491189ca121a156c68308760ab421c490d88762edc21c441b8d1a152c210841b246d23e60a784170ec923de27592e091cf202c51148a791521922195c2b3065512de25b8b8a910b1a4c7374881910200441048c469103005c73288538d2e39ba427c3ff1781212e1338226907b20f400d80171c8120f673380131dad20ee199825500b902b613180ac906301fc418452588661494238460f8aee035214bc43d13ea18cc307829700c518fe21e87670c7e0eec59048358aee14f2100c08b0401088e1c68222900718cc28780628fab16c43bd47d38d6223dc356478d8d060ea6011836125a620f456785a30c2e18e41d480628ed71dc449886190e81088634282210cf91ce604581fc831f0ed411582290692063a056c23f07f6118401189e700d6146c00780ed015a19a2397c2b104791cae26089e68e4f0f6c1f382b48e4b01f444243918bda12c425384ad0122150c03183910c7a26921c8c1a5033e0e444b7471185523362386c4dd092a49b2380c2e92641135607f84d5020d1b8e290851b0de5176e0cf85db03451b5e2db93268157127414580aa851f17b414785328af31b5c833857922411b5e2bb857b20a90a3e33b85ed01220a3a06ac0d50a651b462f5853080eb01d400988048d8314cc147c28f0a6106660cc8aa916f11766178899700a50cd61e385d886270b8c1a4805c845f0cd411783128d430dc43d183c105e519ce33585a7087613e2337c3db07ce0aea334c2d70255199e22792e1257a0f6431c84e303a6018c25684208cc318cc27b465589ba01fc38846518a8e14c2327c483090a19dc004842886af1a0c8d681d706ae4ac495e46478b4a018a303c00d18910016002933e8c0b006c3e945f58d0610822f9c77700c5176e1dc81f08bb3190c0f645af8c2e145c03145998b2642bc1448efe8b270a1c1428f228acf143c91c455196863de22a7c38d076e01722a0c325032114b633b92b689ff4acc35744d58a2a085a255c0170036390a252c5b10a22018a245c63d0b0511fe81e90470ac2410223ec45300c511ce34b907288830a1400c8566884f143c06541eb83d607ba20ecfd705123b4a20cc01d26090fe643e884b030d0fce16982b687df0a1478643e98d2e3c6a025c14d02a616bc025419996f215ec05181990a650f8693084ff0af205d41ec863306fa27d42eb806287a3021403b8f0a879f18dc31e8532879b0d9c3a143a98a1e116c21242ad8c72109428782ac86fb14bc328853286c7152c10f4345900609ea19cc3fd003e298c1368bcb05f3116403542cd8d760d0a10fc21f0a5d0b2e1c6805c84a713fc2bc80d4800b0014129421f800a087a160c0050e190ab600288a6852700145cf4291800a2d72147c005075109de0028b54849700145c14223800a12aa110c00515d5085600286548413001448b4207800a176a101c0051101080600285d883ff001424541fd800a0df20fbc00506890766002829283a700142a741c1800a0a3a0cdc0050599065e00282908323001454b418f800a1c920bec0050445014e002805282f3001417c4175800a0b2a0b7c005058105ae002827682a300141104137800a085207bc00503a5039600281c081c300140c74063800a018a02ec00500b9037e41d853b0d3d0356002843d0c6627d4297852706c5030e00b872a816312bc344817881470ca417940a180522e5434281130dc61aba04fc08f039d027604681e326d1026e00f923c812f001430785530aee27d45a6843c80970d2c0b5404388a2191a002c00503fe080c025890d00860224013809b018d012e04e8043012e02440468a2b091a012c6918ce10d8e23040ec939881331f540e6409781420d6c04e80a3009626e404f803d012e202c460848d02a216dc23789b9007a025c025842b11aa198433984f1013238241558cf68147010c0fe81ff01460d6c0ce40a3800a0274257804313ae012c4dc809f007a025c40588d3100e21f465781fd03fe067c2db8311012e1ed470a40a1808607f40ff819c813f030c02181fd03fe16dc0cf409d8162338465780a3016228ac021800502de19bc33083e90ce60fcc04f809113ae03542c285b7013a0a8427c844c813b025c00289b90322027408580a1026e279c0fb409f8cc219cc04d84f301ee027a04ec9b90322027409b820303fe0392051ccaf0856030c2db81fd03fe010c0d0835b016228ac04b804b01c2235204ec2030402027405180de81c31984339842b018616dc06a80b101c2026c15289ac81c302c467040d5808602440a840b1808602340fe81ff01aa067a050c09d0142066a04fc1ff0d8202c4050809f14a5035606a85b702e90356021808d10e2) (ReplayFast.packedGroup 6 0x286421780c50ad110be78e8f291e6a3be4797853b085d031606287b11e4103162b280c50d323c4a062c53b018a37ba50cca191e8119a64e4823b064e0c544fb8bb30cd201bc09184e125624c5444fc5ad0a5d19a633c800f0046272419389f708ca015c29e858b079e18e40804491939208ec18a89f701db03b403642c1858212447728ee71dd23bc45498eea892319a47838f1d1e523cd400e84908cd31a643498f2485833cf434a8f2681db002429f81650cd603b4334425993920c544fb8a8b185e09640108a77113e0bfc1608164913f227c5e3cd4d05e12f0e01a8bc093eb4cd44fa4a198d263cf21edc2f105e628641a383db06112f0629d856525bd2a4e29d8a92977f19fc76e4a8b8cf200840074a77985e09640364871957a2e0a036c00900da019c07682d71515106620c849323551f1e01b803f1d89011e02385328f3f0bcc53b879e8be30f6c1b58ba50f3d0dce3e3839906e503060048375162e21c42f880c103451fbe12e872e8e531fb43f787288a4b14942028414976f462c5594ba1892a0214326864b048a21f411f82a51565193604284950c9a07ca5cfc01f109d2e6e03b880a972b200440588bb11524d5a2b8c56513d904ae1a7854e80bf017c0a540f1878603c40f881e90cba18dc2b8812a96eb0d241a782ee956b0d2455a430d87be2dd2063c0c7019209fc1864b8b8882462c0f94b8589ba0aac8e14b8386e60bbc18a805c93970bcc3d082f107320d1c02e448993961224259806289db13b40314b7f84de01725bcc08100ee3bd25bac2e10f5d220e1538827947a209c03d803511052d765ae84bf807612fa5aecb5d1eb600c47264b5d806e00d45ae4b69807600dc7b04b5d805a39da25fc035005e3942211c4bf08452d5633f829a969b442c349910c96931a5c88349f38d2e4302281c9f30a052d0e8848693220d2cfe3498f8889c308ec2704b398d263fda593d1170d264442591c6971fed2c8634b910a96331a5c74e43b9877203fa575c48d1449295601a8a54958f1ac456386aa8eb32bac3ac8f7295d70a9c15590c68ecb174c03140478ee224b43b283c1008d2ad616a823b04e126de16982d70cbd063e178818f05dd110603b8440830b01ec0c24337970a084a024c3370091215634089b68ce701f442a43f981020fe22d8c5b10ce520ee1a4883a879b02041e6409d8cba0272452c0851149199e3418666956701e45b5424b876e092a089c69102252a5e1ff8a96940f145c50340f38c8203ca3b5c6810ed5184603e92da8957007425545678c22159a151c689054527d600e840c93b718cc5bf40bf804202fa498c6811261200e30888028b5f16ac2d7459b8c26166a000c00113b527763b886810e7e0e64498463b8eca18ec3b14987810a4712089c11709820a6402681710d4e484c0b98029130a044c53786a70de519b635089dc8c7b10944c384090ee219745598bb88b0b1d9c3b1866d0b0a18f42d3806293ab021480749018d2a1a747f344cb85164b72262c51b0996131405b923691f70f0c1de814a8fbf2ad435547bb8a2613da3acc2a91f0d1bb62d385a90ec6052c5b346d9810a1b62209c4131ef91aa600e875e8c6b15bc03145b58e2a018a2b4c6991dd1130e1438f02883b107414282871db911fe23f84c321ae158c87344c38aca15a486743bb8d3a39521d5c16b0a650b2e7d38ecb093a3e1a14ec63b11f5084e109920a84470edc02942158cc619ac26342138f7227d4343873f06a618d41ca821305be01741b887b915421adc99082f284271ee44fa86870e7e0d4c31a83fb07fe1adc37682150426065c02686af0a2e131c30887bb0776275210ac7b90d6e1a1c376873f0eee2a841fd83ff0c6a27d41a983ab0d521abc231821503b2131c32c86111201085634387b90e7e1adc376840107fa27d41a986350eee0eac35486af08c61d64005839507be0a7426180bd042a019c16587df0f3a088c2da46a98c6a1ee435b86870dda1cfc3bb840107fa002c4fa83530d520b6c90784c3097602f410a875900d20b2c57585b487571adc37683ab0d5e038416d920f04e208542c687df0f390eae1fd83fd0a2e119a117d2c5075608ba3acc5a7163227543ac8ab0963318443188062962318cc27846358ca61adc34387b90dde146439f863515421ddc480861100c518d635b86870f721bbc39f89f506a61c5c16586350f3a0dc455e42cb93aa271c3ef82ca8b6b16d408a81530c6e018a575c6b70f722bac31a82e90f392bae17489c695bf0a240e646c995421b242044ac98aee10da562c9a10bc6018a4c8c8c1101a22dc4318287240d22b62168327132117e6318858b0cc617e231fc3fd0652028c31f867c8a4b202c45688c10a4a1052196c5cd13850c76196831d00b92af617e830100b9224600f8b248e7717bc9b58b1706ea49bc39d879f078222445d2478b8d7617ac24144e98f1646da1b6c07b06d912962bb84e9094a10ea554c19311a219221fcc50306ce0fe2548ca9120892a5e045874895231a5419c903c92530ff481e86952089037e24a80de8f071e0c7ee481d9252004c24c810b116e20740fd4a53810e046c3d749e185aa0ef44f040a184da1184050499b8066266a526c5ed0122121427484e30a6214cc2ed85a30c36018a51ec07d11490ab622782ac91871ee446146cf82021b3c0814a398012)) (q (ReplayFast.packedGroup 6 0x37c4458416990d220342189195006e08c40b48f908f1705b45bc4711850a1c423b1c7b906111ce601b8b9f1ca91b961ff888a8d53006459e41fd8d2e07f2217c6d110b217ac35d86ff0ae610ba241c019050a1d8c10841ff94ae21642b985eb0dfe1b4435d83ff0cda2bfc1b982930dca138c3c541fd83fa449c1668fa314ae1a0c33f9107229a0a1c35441fd87fe1aec40785eb135e46dc42c86d103fa07fc37f842f951618643d084830f3507f6368853503fa01c439c8599225a43ec792801d093a10ba5ffc31705dd2ff68c78a0097f70064142920697f3021400e8285092a10ba5fbc02306c52fd6142920c942700545094bf38ef64c541a982ee97e31dc42834bef848a18025f6c86710fa08348c588a481f70c9c07d4beb8d2640b2509c02f14252fa62b2939e973b0a1496749ad935a2e7247ec8fd10f92f9e01c8be58b9647125f1c8c116a52f861fe920a97bf0ac49014bdd805a01fc5094bdb84c6210c41f8459159e1a049954bd78b9619525e9cbd3115a2ee25eac03517292f165e286930d32422a5e9cbd11f952c2e1318b0a8583021400e8495050a4c3c13d891b05812f463498fc8979f145427b4bcd80fe00b45ca4bc5a11a1a5484b48bf917e2802316c06308a6080a2ffc27b0c5a17fa5dcc8511f852a4e1458a188e1300c438448cf850a286231fc78d089e13a219cc0af01460ca41c6833888930214467925c835b0ca42c081ad089218fa4edc0711cc50a6e29d829a93af0a1c20c44918cfe1dc43dc83370e820dc41d8441989260074248853508322f143d282f5022124b634084010cfa15dc49687930a65264600482ac90e30f7c911441b889e1a0c2a5841b25c2276c2104763a3661b8239aca9302dd192e24a80790c951cc634990828be7124c09c443b850e0214249801d13224d4c2174203840610ea1d8c6b704260bf455e87350e2e230c1d881d9241d15f634b9096863b14d4109412ba676065c5bd40d98e62036405780a304be04aa0e9c7710d064af42f98b4504c215f412f831d03a627722f9d2e1257a18e4227868d047e075c35893290a2617cc0e984bd0841167e90b8870863b0c7402e859f048518ee55e82f089d30fec3b8880f13ae2ee41ee8349069e18ec3b1811109d21f923bac2870ebd0ce68db87950ee21dd418440ef804209b45678339266e0be40778b60977b1fec42a424b84b64cec181800516f60bc4012824b265d011e2008047101e1e4c49647958ec61e545de4203840610e25e5c55926f52f2601482ac977717545c64ba7810a004450940f981f201a25c5d23100b90976093825d00cd191e318864682cf19ac0b345af80ee0a1400c91f2840715ac10141eb8b5e10e20a6c1eb02992dfe1f8848d0a6a11bc8f4925c96b34af4970855d09a221ea09ec5130a3a04f21cec68d0a964be409b842085471a2435c82a3036a0e743784b418d1213b2556c45b084113b635c8b5889cb1394276439d873a0192154c2ab05523dda526c0910bda2ab42429169149929de2d585a50a5d155632c865b0aa919462e986509493151c259806314ee14ca1d5c54713320eac562837d086d112e253852f0a86151c21d844b1492018a408cb6503d90a861ca82a0894b1294408464f804647ba253c4a70ad6138c4cc84b30a61129e97185730ad6129c4cc84b30c9d130e2618f31050a42d2261c28909850d16142834482173e8c0858eb295df009c42744cf811e12cc0318385090907fe32c865d0cb618c431c81ff099d29362758a4c8847009c2a38422959b199433585551527112c210850f25c52a2e98f829d25fd18d62be8634895b113c34187de8837113c20d44a7895a129a514c3670e9e47f451448458cfe1c5495b44838aee0a7213bc6b9016212bc4dc8277036a120c0048435108929de318863909052446047891094ab152c109416b80c605ac2ba85329433005457749e98d363e22425c367168119a600d849d0cd11f4618482ee8ecb0bcc1c682ee8967177c3b244a9896612a403147b180323b523b4c02d0881133e03184cf0c62120a334cacd02d117f62fe801900263a1a2fecefd002a39122fbc84b00b909e613c8289050e3bf2076c287255e03b22b4cc7910ed095612a825700b9138603b917717150d3608c834d0faa10ea248c9310bfa2a82217c40f178a228c17a9171082b4a1c17842c1a2c62f144338535231e4d44298429b8fa2202c20a4259a46e2eec212420b8042089a078c0f11e21050e0a180fe822b2dd45bf40f18d263c3a062c0c5108503b6143820a818b27dc4e48315047619e4062801101d903164e48315064e27dc14d80c51e3a1a4c78d40c593920c5406282f1064e04545d3819b01e2020477c86931ded03c64fb89c9064e2efc35f8259018a0bc41ad8115054a19dc13e887d01e20b047838287241a00f4794834311263cba160c6931dbd0a6e11d8679004603b6076800e822b2efc4e483270d7e0454767869905363b1208ac9f713920c9c06280f105e20d6c1528a5481e32efc35f8ef10d320a6c77440c5977e1afc14d86810cf212440078023177e1afc12c89c9062a0c241cc839707ce19dc17482f5064e27dc33793210cd2031421f82c0818b08ec5df86bf018a01bc29f81150cd61382062c679001e008c0088bbf0d7e19dc4f4812301e213840ce8769262a198c32d84cf0bee) (q (ReplayFast.packedGroup 6 0x1ec01b8b9508461a0452285770dfe20d4297866b0cc24db2211c9af102a291449685770dfe20d4297879307e316b43b04383870600021ddcae90d3603542bb901283571a5c88940978f1a025a0bfc69d02fe06ac072800100220ab41f089af159e134400e8fb311063fd20d5c17f00320074008800101ca06ac7f78ed91ffa3ed4153872b2002400c26e882683573fbc76c89e708c206ac21184b902d5025e37f857708ae025c297438380f600dc4009171135e1a5c24c417f81ca00041dd8aab159e134403d8037054e0e0c46a817f23890fa64d7912c877701ec01b880122e22ba41f089af159e13441d184308003000400a83e90776396400e8f850f1a171a1ddc3e900020054072849b1cae0eec00e801507e2394a24dc69d00020fa4072801d0b02126c3c68f8c8b033e0c3118f8089431a7487b43e98d3a00041f484a1002a28b434b878d224d128600e8b4887d31a741f443f180220fc224dc9e70e1a4b4a1f8d0a50e1a0fc21f4c001002a006400e849b0d2e0fa420a85cd002a007400882a707460a1c43e86d9231e1344250848d09622b3c8528e9c896343ec4f38ea88937039400a8ae909361e3451a449b803a1a5c8804415a2163adc3c6912c87d32f847548f250e5643ea000c69d00010e263448420813317343fa4001871202640728f8f1f3228c45f08fa1050e28649068e590f1a3e14449886710fa00021c4c0e501320e2420a83e885f320344924129803e2b3c1b082f90c7204a220ac03714d221f41d18a0e87d31dd489e438981322f8447240998712026407283e9082a1c44258849b00622dbc34b84591cb9126e1ae869709263e9a20acf9101060a1c906803b25863d7c7cb80af01460bd41ad89e287d33e347cd8081050e286472b836107d2201c304887d05ea10521f4cb690b02170a1c4c099063b2f841ea409981320c74072838907d2126a282c0270559126e072849a89970ff435a449b80f600dc403887d0dc910c646c9062871301ec01b88070712009c34184310e4614d4214848d06b912661d1912c886321f41d1911c871301ec01b880b11822ba41c4912d0fee43ea18ec0e501322f8418e43e980f61b8218ec037063a009c2608ae90936261218ecae900f600dc40588c1071217348cc920d091a09fc3298723226614ec87d409981ca141418e86f707d202647c78fa108621e3472c443195263b2204cc3e90dee0c7407288e50f1a283c218892b0932026451643e98dee0c742658f4901ca1e3422783e900622dbc72b43e98a0a20148d786a907d23b1a354c805235e1ca4354876d8d2e3e72394c3e91f35132e37b831d01ca14143948037100a46bc40388670d2e132c1f48f2c89971e341f4914309963aba394c6f701ca1ca239cd31705e11ca601b86971e4a447c354912c8e23113c5b7470d8a6a2baa37bcaf706390fa695f8918863b039418e8ff30a0a0fa478a8f131d861b8601b8a168d5312641ae45c38d363e7a2ddc3fd101d0c7618e85bb006e3d3401b80e50a0a3b0401b85c3092a17344f28f530dee14d41098f4f10e6264a2e1c0371e9516ee2dd84310b76170c0728505101623047a6870d2031170e072900a8b77039428285bb0d52170c8f246a98a0a3d2c40291af100e21f437086a90dcb0e8c80646e195ce14a2354d2eb0425181635b88148b87202c5f145bb8b9a1646072892e893714d4391431d89360394282880b118220148d78ffd1ffe3b641af87f7092a4014800831d0c091416041807b10dd126e01b8f4888631a5c79940998516026426540e581ca030604880c0883f006476c43f780220ab21f4c6a909610e0e03e8037054e2092072c0e510a103061ff80c1001d0b2e856801b1e0d039634b80e51fb1033e24680ce84f3007437340e58d3a03920feceb3139e3ac2072c27901ca00745778b2282d30a1c50c40e582d209e4100808b03fa08b435d83d9059a03941658b5d07061d642588081100e21f41ff8a3d09350e0e040880714160ffc35d880f1676107c1fb42cb81160e0c52b427982d209e400a801905961e3472042cb803200741f4427982d20b341658279006200dc59a427983fa05a416680810d760ffc21891b70102201c43e822d04f110c61ff86bb101e201c43e8a0b11a60b34453841f1f563b3414286e0859705a416681fd0d760ffc3c68431006e203c1b0855d059612c634b8f86859700dc25889ed0d2e482c16544b1806e0fda218c1fd02d20b34040880710fa282c45488d3045a0ffc21882798eb209e424dc6972416442a218c3ff0d76203c43e82cd0c92107c7d587111d99107e43e82a7147a1f8c52b43a3854e28f20b4c169002a00641d18ed90dca2cca1d1c169003a0e8c35d80e504610e8e0b48019003a0e8c78942318d2e43ea0b4c08103fa0ffc35d880f241605a48db8231111616440458697086216ec59d9363101508c6040841f0a0a08c220fd12f050e126a072c0270962107c3b6868301ca1092282c08b1676141440545bb850e43e22c8d12f1d560a1c0408a18846343e414382308a0b00c439c41698d2e0ffc35d880f03fa1e2c8db920b0b3210c43c585991432126c11881690f8e483224dc75f1f2910c61ff86bb101e46dc7f7808f22662cec434880b046a4652118c75f1f0105a629d816911a622a44838def0a52141455c87290b8616ec24d849d0b22) (ReplayFast.packedGroup 6 0x3b400882ad1cd103b607686971d52141428442f985f2013c34b91651e590be6046864f1cd50a76116869d151108c601d8e80800700040018231003a005414e42318d3a025c0018019003a08c214ec69d067101462468382809f01dc4674003913a2c8c34e80030b2202140008097011a034c0768aab07fa003c42980310492286440587ff174e398c14086971056206c2e085b9091e14dc2028051009e07e469692ac84631a5c18e41b180ee06c20ebc6170aa503b603c80ed0363201c43381d680071a740018097000208c40008097053a2c5c17a808505f2026c44881b11f6a091401d917885f33b647688be1007610748ba429da4de02340ed81690136046c0d889e101fd08c604a8169162e0bd403c87b30076120c7de4003812e0004072869d000507f604d81b18236007c9378b17068e0dd40468b370e1e119423181db09f6181c0d8926282d30dd458b808d03b62bf41cb926280072c5c17a808d0082000c76d80770906403a04bc1fd003200740088001012e0ab40b440978002025c0fe8231002a006400e869d08020ce44458ed68463005400c801104620fec156869d1d4a222c7904231803200740088f17164a12820fec69d03fa08c407283ab155508c634e80e517a6025c0fe892b010608c434b8eb3224e00c44768be1229908c63c68ffe83fb1a740fe41bf82361cdc0df41fd846207f44d78175053a03945e9849b096203542bb82f9135e0eea0bccbbb02f2080a1ddc03101062e5452542f981aa15dc4d78083084600ec34d83ba83fb08c414e8bd30936025c0fe8e990062020c5f088ed220907f604b8bd317c207f401880831016249450741fd9d620be40fe42318936132c118869708760fa214ec097000212642358acf08b20d845a4816f89ce080c2bb816f0baa2e3430c829d135a14b214ec79b053a1e82235c46b0933126c0008499159e11641b084e709de130c4d782030ad615dc0b785d5171a18645f9866d0cee1f7a261cacf09a200044488bd30106025c5f085290986148c460892511664e62294c0011122025c5f084c32419148e434880d13a112660008bd30936020c26584011116126442b44cb812e239224ccbf92696126225cc80b118212546df8b528937039404b8ae9045a1a5c89f860f13450ce600885fd164a3a5204bc339012d124682792c320a50ce600c801d0022000419c81698d3a05a219cc2ad164a3b5a0b4cfef1aa23b6204bc69d012e2f4c2e681690672124424d8081097212c497084d1130e11c4018803b118239fc740880d139d12c604084b100761a5c476910a8963413c2588e788973020434b912d1d5212c601888ec89372f8457b82308923188c020849100763ed219cc169012e12c45e983390e22126a19cc4b104620ce434b912d258644d2258cbe11555126e7f78ff5035a4b0c7fc449186ba123434b84b082ff00c40bf409782d203945e9869d012e2ba45f0808113fa0a1c50c8a3482d305a434e8bd30b2212445558be10936237c4fc8e6c89371a6c5f08523093600ec1c58697124a407224dc40314563f044eb8fba89232f4c04085910b9a1264040800109222f84448841d1da200ec90644919f6a3b6401d849a82ff00ec73e416981ca2f4c000817f0d3a12440408aab17c206b434d8e7102d24082248c6230102173424c8ed9010e007c08d888b092240043fb88df2586124c4c988b70a6a1b74803843f11d61b22248c4030a461a6c80380a309220d6c1b583590dba031c30a897c89370204906889906b912665a988b71182218c4068bfa82ff1a74072822d02fe3ff222bc68108c2008c31e412d822e1304096431d9e36115c87d423388ae3a5a096c45b0259075e220823303e503b611b82350ad22aca001ce6b09963ff2000c31d00022f4c001801d1e8e459400c8b28800703940008bd3063a2c5c17a8015003a00440018499054e126c25c828701da091434b869d200642940eb848d0e162312284ce470f1a3c9225cc6970d3a105224dcb1705ea0a9c00a8019003a000c24d80ed048a1a5c2358e9d02523c6a24dc01d1641126618e8af717c20074235c6970d3a43ea218c78d1d5d0ec6268898687074e648c3840e863b0e0c18e83b1010a00045e98b1705ea1a5c7d3828707aa08dc906431d8d3a0e0c18e83b18d3a03940008bd324de2c5c1d18375076210c222bc089099510c65e98b1705ea0a9c34b901d07ab229414389d2876319fc5f086b7045a0ae415f8a95236e028c191867d07620f5489382a709ba256a1eac07f006e0a9c4ad84dd2266416c87d88130a761424469846b0a510e8e9ad85ef0e762c5c93783750f3e0d1c18487c106e50e0e34e80e50eda039434b8037223e2f8403e8809074505fe0d689a2812f3ff43c68ff080031a7400080e502fe025c1ea801500620eac4d78f4b01063d1c5ca8f4e812f05fc04b8e4b02fe0004072801d1e920eac1b0857713d1025e0bf800101ca025c72a8e57010608b472b83ab135e0f847298e5b16ba2e5204bc17f00023d2404b862a82ff1a74072800102fe0e0c00e80150dce0eac734442387c239fc21d8e7887470e8c8a143bb9d722e5474f404b809614ba1c1c69d000203941dd838308460eae4d786830276113c39a854b0a860d5c1d5871b25e24b82211c00101ca1a6c01b807b100245c44d784230d2e0e8c8854423935e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b249b684530965185634d915c87671a5c1d946138d2e4122304c7d50d59181e1b388d48c0b010c4d145fd8eda3dda2d5c9f3220112fe3498f9c87cb1a4c832413b8fae3c5400c90aa81d33e743498f9e808704ec074804307ca03bc41e43e581d2130c021c13b00850cce25083b506660f941bb44a185de1d9418483dd06ed010e307804288a322047fb404388a2010c07484bf0b611146074804301e2034212ec4a11d3d010e12e804308a203a4008846901aa149c2d5843884bb094c077825c8b8f14cc5e5852e84bb03a430785c30b8e03544e4856b0a7e09744e4831f0576210a2e3c69b0f05170e7fc801d1fb5170684d80191e1116e64408fb28b6322047ee40d184f20342261c7ab09863b5a21dce8d087516ae2b98bcf01f112fe074813b0b561a6c25f45ab802e48ca2b4c5691d3e006c72445698026005c78e44bf91023a7a250c6931d39120e4c78fc088d71a5c85e443b9d0a426a21bc6932229103699f83030d1e0bc41da833307ca1f2c5a840e98c1e03a21bec37d053103a6074840d128d04ee09d92bc881b1a6c07443a3862a0c7c277805d07321c021b9c04d02e20bfc12a429587464d6c9058294853314bc464843682eb2efc30240e982ea03c407442959ab617bc1ba83730f3d03c634283fd04b6149c9b3823f0c1e092c99d867d09062d14356817b05fe0a42074c60f01d205d45e4856881d3183c0748253052903a60ba80ef097e0214314860f02ea03bc25f8fe50c42021440091e31016230402780f102e2009414c82ff1fce0aac26e865511e603a42db848d021214c49278b63019909c6012800481df0ff401080ef001d05d6138843b135e2f6c23483ab02ea103423584a11eb239d45e69032894311a4206846b135e2f6c1d584a1010a2e542d88f6c88d726bc0ba8f6f0b6240d2206c9af17b611a41d58175081a16ac04288af050e11ac90645ab935e05d44568a3a881b26bc5ed8469075616ac4d785b1115a10322d8c3a317a616b606a89c90aba245a2d5c085115e164440392cd006a394a2c8c28717d910ee13889af08d20eac0ba85912076410c21d90308b2309c44d78469075602142c8846904e20eac4d783a3177216ac21d8f730846431a2d5d0eb112a3dea2c8d0a321362f547b544a78a86292209dc4a7027502a600d80a8808f011c299458186922e2a296c4af16810a8e25782a28a471a844e5430d85aa0c32289c3e7136d0b3e16787848933196424c41d383a618fa27bc5431331122635c848889df485c5c144cb8cb616c2261c01d0f6d097600f825c8963100400744ab895617f224fc6b7118503ce28a80f280030814000447d8cb61bb20fac1f51111119619488f8884701f432243398846035404bc56b012d04ee09d8338886b1eec970435786ae12b497883ed0ef510367d386931f510e1623e838487c32cfc7c343b1a0a21a4c8294385887213dc28984cb0a5909c61c2846907c209c47b590a920620fa45e9846907c240c47b58035081a14cc24f85b7076110362bb8a5e84e30e141388bd301aa15dc23483e1052a12c444a83b2852b1194822427181aa0e1420684350aee15cc23483e109ee0a5499685150a2609c41ab84ee84e31004340880f0d561abc35e87790a4609c404d84c305e60bbc1b78abc89871cf40cd84c28a470f7c16d83330de61ccc17744ef870a1034234857309ee144c21a85770ad60f842008bf3108a1acc1228b7509de09c404d85230ad34324294c693218d148e21d864d1e1913be1ef83e709cf0ccc3e8440da5c2103424fc52f0a6610dc2d585e30bae11f2206c4390aee15cc2b5846907c2114c03185d7037214c429a8fdd17f248d21c2c385081a2f4a24cc613052614c2206c60f01aa15744e4830b13ee103424f8ae30931127e83a89671f5d10364fb83670ba210345c289aa881b3d443e48fbc870b0e14042849f25c2103224fc9c9063e0c5406a85730ad6183c4fb846909a210d427b85150a26132c422883f0a1e127a265c31f062a132a24fcbf3108a1acc5c58a15093e0e5c06688db1ee23c14744881d216d10364e4831f062a035439e85730ad6183c4fb8439087e114c03185d70a6214d430d81a106b60da45c5823f054a09f443e8193081a3f42261c2f1171e2ecc513819c89732b142eb89a0870b272418f831501aa1cf42b9856b0c1e27dc04284c308724b84567843f08a6018c2eb81b908460e1429885350526186c0d0835b06d2066c5c5823f054a0a44169827d0de621f40c9840d1fee139c7c584dd0971139e27384dd167d139e5938ff5050e1e9c5a744c393920c7c18a80d50e7a15cc2b5860f13ee11a421a84f70a26130c98a84cb8d021abc5c583011429130e26885130d6609145c58369142a0bd41cb820f0342219c2db8bfc89733a8478f881d221d0e0e09d8382896343bc1f48f7c894300d442e449b9d0600b47b244998d2641e2241c77b262a4dca235cf5d1cf1119634990468847175c5c6441d8e0a231a1f4c3670f910eee24a864d261e2eda1c1d2bd06734b842b98295265a13dc289839d06ad06e604486590372175c2ed40d781ae09ea18ec4e725c50be673888911dc105be17a8b1717a503b634e8aaa812f15cc3164001812e0e8c000404f80f212e2001cacf08b205ba000c0030d3a025c00080e505f203b4027869722ca3b7a076c08d0c9e) (ReplayFast.packedGroup 6 0x15041bc8243175219bc15d830906de0baa1bcd2f3064a076c9af892280471a0c011846113ce115c563877304b10cce3b889b285a312bc51c8651073a1132160c5ed0a6214cc2d180910a8e0e4416042cb8d72023c27284a9090d0b0627284848193042406442539cba00d4740421ba046409c109901c8407267481341ff85561da20fcc5cb0f9e086c92b88be83d7135411f41e9889e045a0e5c085106213741558b2f0e4907263498fa28363000c0d888af1fe506c6001901683573e8c3498fa481ab045406a4195803206c20bdc09b17a505e6001889c82af0a1413d41559d9600d477741419e822c7c79d413f822a010a094c085077504561b0859d0eba08ca074c0031e65037e0468003153610f408081e316cd010e06a836108b2010c56740d580060d8422c8acf160616741318843028e04a45d8409787fa482c5ed404f8036037a001c2530005005e00e801b1df5000e3078003089607fa001c1eb0406404c07480170406035400183fd267a025c33285270d0a20540bd8feb0ad206ac239804f1dc103a6101894704063fac00b820303d603542ae80031ff205e42e180970bf6272418f830b06660de40dd8bd320263f6c7e09025022a00bc75f85d101d20d9c2e8841d117d0456041920d1cc604fc0a08281091e07e40e481cb1ce2055c0aa8d371135000e00b80d5012e07ac293820301de224422c819500060b0408a81e9129504563328bf305960f6c0dd836f022a139c35886b307da19fc38e41e9802e035410181eb112203bc2e180970cca12640ca82c103562b3c268868103d22e342a4874717a616dc17a8af1116e2304431841120723bc414291628583432486f90a705823c42101c69b05a2080c00b83fd267a07ac077868501aa149c33e80970cca05ec7f080851f62220476a8495233a39921a1c3ed056d0b4634d80170406149c34280d5102a025c3328fdd02f71a1499d825b265e2e24125877b0d5a0acc02e82ff02f5013e01d804e84071a6c973820302f2005c06a80970bf607ac4e4830b063e0ccc1bc80d1167206ec5e9828f110a253452780d50aba258c3498fbd0ba20d9c0178a2f241a04fc4008e6312420a040aa8157108e123c3c482d1031106ee04685d706d206ec0d143398d021524180874682f3005c06a80970cca12642b98527135e05e42ea8bf30f3e17c41b8833309ce0fb45ba866d0cee1f4a199c9c9062a1604506805c85970ccc1ed42c785620a66186823e84071a6c00b889103d6065491a852915ea0b04968419588b22b3c1b08017008727241318843032a010a072c01b01c907fe1d580170a4e0c7425c841b002e149c18e844f257a4b8427b85f503fe080a147c08501023f1a132c01b1769082e132820a84672d5458541ff897a0d5a0f5c527002e13ac4ca84a50ae6133a066c18d019907a619c801683331ae41a140e98e061c1c1e640e5892a464c5a9404381ea01ba00bc25303d203a40ff890904a607fc0f5801703d2104a00bc0e503fe07a40f580430896005c2288b5d00f6201c43e819906ce46f47f3401781de005a0ffc577008507ae0f483b3002e03940f48043089603bc1878b5d081a07fc2dc81ea83ff01ec0e38a1105560d9c5148607058e16dc41e84d10a6214cc04591f1090907ae147861283d3005c06a860f13924cec342825b265e092c337829125621ab20ccc61521dd03c650e81e9077e1d9a074c043134a010c0488a4d0bda15ac2b985db0c3a018c27185170871039602180e514ae010c00b868b085d039602186bb1c0a005a021c60f002e03c43024017802e112c1c180178c1e26d402180e9033207ac00b85ed0dfe299200bc0e5002e066407480370d2e41ec03d823281cb010c0cc80e501d211aa00bc04301d207ac30790ad0596005c5cf8e8a83d71a6c0ccc0e900860df40ff81eb213642a41c290a703321bfc81885ed05310e1607492d103d7010c074837d03d60e1434989f7115a40e42d6907c870b27dc83d85ad206d0df6008884f098503a602181eb03fe15dc1be80e9006e1a6c03e82a715e6181c2be430f8d720c3a074c011003a006434d80e886fb010c0f5838506fa15dc129848286fb15dc0ff84bf0af20df4879457783fe15dc37f86170a5d15e645685ad1f9512fe0ff84bf14ba1cc403e874b006a0d9c417869311da2fd42db92350df243aa25fc5ad17a112962719312870b004400e8019109e3b5a14cc03500fa0df42bb86ff0ba61294955829886fb00d4842828f21d906e65398baf0fc104ee2f680910d8103a6307884f1e39010e129804301d242c44308043216222b449940e98276010c074860f229103a634b804301d2186c09dc57901d3010c45680e9115a010c1be813b070a419c01a807d115a010c06a85730ad627241fe88ed17ea45140dc8f2e870b010c1be813b07ca00d4349807d008603542b9856b139222b41fe88ed17ea450c79681b98cfe06e41c2867c86fb010c7ea8bd3008612fc30c85fd0b562f4c46e801d103222a4310837d0aee452434b90de8c43000430dc60f21bd186625f85798086267a25fc043085622b406a84bf1f3e15e4881801d0b5912fe02184bf01aa2724185855d008611d400e896707c911d6349910084670a9c303413b8276007400a8232851f01ec155860683d70a3c52685ed01aa2054298857308ea07aa30bc5d3094a)) (q (ReplayFast.packedGroup 6 0xd348894097894a1a0c4c892e1089e22b40da80b1121a132c3ef407380e627dc096809721ea43ec87b904b00fe137401a87210ffe29ac4058bd3104621f446082ab039611040448f12812f025c5f0807d13ee05bc8268e79209e03ec248416f806a0e7c53588010b22442c74d889503fe2f4c78c8089073904b64fb80ad15ee0d5c09691272236415c89282ab112a05bc1ea412d93ee04b482a831d046607f2096c25d074604b489643a3806a0aac339842314b222542c98ea706b62f4c04480ea86af27dc4568356869b108c886425da23e108c88e4233931a2f4a100c03500fa201c100913f0b224532100c423112a44f2039c6bb07fe482c8db89f700e643e487d8423209501ce90b83ff24161aec8db880f13ee030411988ad13920d3425283a307ce097c351823f06b60a949b886b308aa0804039827d10fa22b41d892cd04b90b2603f82c8873b478c1ce42c989ae00e44058525059101ce03d80731de5120e26b807f17cd11e63b8873f13ba1f2a225c3670b9e17fa1afcfa31f560d7c7c3443d802a2c1a19fc0330d2a3972198c08b225243f475586dd005a0cc2053c28b093a029a0a3c8d3115227d208ac003022a0d845aa82630b3a1164581814700de1abc5cf8b6086631b1c19f412d81c60cc208bc0270112045c260812d08be2e444c24331850e01f42c891d3146e29ac75683311cf50f363638b3a873f01f474b910121fe28dc155828725210cb60018683257a4b845668b46865701ec47340eb805a01fc40091e3138613742db80ea863b39ec196905a86373e4c3498f9685f3100440742cd8d7210044df42998d320be213ac003031311cc56d41518086037e0018a8100062a0a05ac43d1fed015e23c8aad0965010e02b815117c222b40c4805702a20b3405a8275008606c489e40b58086054413a818900ae2d344e48bdf053213bc2cf867705ea0d343c88b450fa602d43ef404382a209d40c480df00ae0b341fe808501c622bc4fb90530086103474f802f11d9037e02b8151059a037a13aca5b00ae0544166827523f50626456805702a20c745ef844f257a4b84256868325e2167c27f415182a20624163d127115a112a130c3e7061105460a882c700ad07f682a905f01c641620a8c261031222b402b86c517be27dc2cf815117a60a3c54781fd1fde007436e8a870d26447c071912c83fb22b46a880ad083e16649069001005e3a8c0718eac82a3015c5ef84ef242e272418a805d072e0ba417a82990cf627dc456808d24be068c00885b7151e0c6c4658863041e08441228593050e35440fe911d02a22d3218dc8ad0a5615948034261915a015c35d89c904c20e8a0c4c05703120b1e35b829883131b1402b82c70d3206240088019115a0a6433d800f010e3b820c4c8ad17be27dc27782f505f20a1c108847308c2062443342f98d2a455a163c6bb053322b45ef83a31391098604780c1056227dc14c40518426194c29a805082a30074042805702a20984898905f1d5a28bc2c84261a5862a720a8cbdf011a076c97982c7065609840a8805d24be2b740ce839f0cf61e72163cbdf011a076c979832b02a201740ce81b7005509860ed826109f50a5e139895884c30c6c0a842038fe246620fcc43d22b9071679286931e51067e017819b9d521a4c7564189810a180a04ecacb17be09844ee805c80af015c80c88ad112d015e0cd80b3013a015c5e988ad051e067c2e6820306ce140c2df8285109a20340c4874f038a0a948e0829703f23ef476f8565010e1fac4ff42979f82284c17c419fa026403c80a87cf0b9e0f3416382a523823eda02bc19b01660ff492f809d115a067c04282030b960a5c5d3802f16b2120c2b28693273e21ec73791f709a2015a241c2f917423fe214bc297115a120a0cfc8ad01bf253480940b3833e3f6202bc05701bd027604e80b2897b23348b8878089731a5483444ab8d2a44fa230c69508c112a608d801f0e1d128608d801f00cd123e04280771db511ce34c901281a3004400783fb01a1055e03b815688d70d9c0408a6c8337118c80188ad0dd506460c8831f062a066a231c8ad157d113634a844c8337066c31d44618d3241ca22bc6090d5d1076346841c889b1a648a8444b8d2644aa21ec6950dd510d63f7805c885f1a4c89841238cd6118c091853f00dd10762a68420883719ac3b983d988be1f7a1d9c68b032e1bc21abc44f236e4af4970890d0c7210d49bb419f833e20e2163c36710bd0a5e1fe925f06f20c940ed83b30481067e45688da82930c948e08b9926dd02ce4568ae5132a13ac04784391392169419281490b0e0b1c0d48631140e121204ec8ad011a0ff492f899509d610e406f89c90b4a015c19285870bce078c04e80b3033d09de1cc8762846708cc1b08b010232167213ac0e31fb506d64dc92bd04ea4b82058c277036a0a5c05842758cce09d41ec827706ad0e2e01e838a85470f7415144138bc613c2208c2d1039d0a8e1f683170775073e22681cf054604f427c43878a8a0e1a206c01122c212aa1edc531120a14ca075cb2d01d50eee55e82ee876701640a540d7801227c4408810680eb17340198085002601d44cd835d109221f406b43ab8af614ca1ced1711176072a1c8c08903950e1603b8385002620221c2c0770f690e0e346866b08be1ddc3ef437d89420bca175d2f3064a) (q (ReplayFast.packedGroup 6 0x14604b800700e6007406a80512256036401a911b00fe0162028c8ad012e03540e7805101aa025c0038073003a00d408b807f01d60c9c3e6824304820aec122858d016103ae01a811700fe0ff400e915102162e845e98f350112026c1ce93251d69014604b80d5000e01cc00e89f700a244ac88d9057131a449c44a8bd280a3035404b805113ee22b4835405180e6025c06a800713ee007408b88af174204a45e9898d162e485c8a88f3516261374075914f03b20142075cb17012e01cc08a86b701d60c22094c895115a454208bc8ad2281045620181b082170fa444a915281d7022458b81b70732498c0ae8b1481ab262c04bc8ad012e3d54587809780e6007404b82c901d5025e4568097200e01cc04b80eb0216045400e89c9064a41e483989ef01aa3a0a08ac07f003a00d402c801d022a44ec5eb9134822b00d400e807f0ffe208c535887d102623045d08a5122ba04547a1410b915a01cc04b80eb0216045c82f9135237646e41ad8bd30b9a2e1208bc10b115e27dc5f0906e821701fc00e803511da2fd4085801d00b1042e01a807f0ffe208c535887d102623040859135022a3ca2085c03500fe1ffc4118a6b10fa204c45488c111a619240a0810b022b00d444a839117a503ae04b8073000e03ac01a807d003a016480940eb93ee22b483340978d321d2c039800701d6045c04b8bd303f201cc08a8149003a04a41fe869320ea3bbc2e580890136003c740802d174d0456003814907c9025e039800701d6045c03e874b003a045454783250d2644dc0e581470a82025a08ac007022a01ca08bc07d0e9600740988035126e045c0b785cb0311045e00e807d006a159496f85350d262f04569900f14a2086a075c74b000e01cc08b813f23722a3c00391b900e600741fe81c90252038c075809b02ea3bb2075c073000e0724071801d02520dd48dc8be11dda41b473f8089055603aa0e4d1b907c904fe08b874b17a607e408ac01d13ee04fc08a41178efa01f400e80350aca2f0434992df11da14d410d411587ca17343498bdd1d01001e08a8007022e22b47d24117800e072408ac115022e001c45681cf829241aa06cd05701b244aa08bc115000e1a4c0a49068822b001c039801d006a045434c807d0d2a01648a84115800e01cc4c58115115a44aa08ac8ad22a20454187914e822b00742114097805a417475583250b39001e4568073000e140400e803900fa2afc02cc3270229001e45689b500e6025c003811700b2052482f4059812e045c03980070d2644dc82d80590a8244ca02cc325028e422c58d83251752090c12082bb11f6016417541478a760d9c25e8a98822f01cc04b8007022e01f40a389c9039e0c94837877f01aa28dc7414147829241dc29d801d028e1b1c06a849a822f01cc04b800700fa045c4e481cf064a1a4c836877f01aa28dc74041178d2607f40a4853b003a051c08b86c683fb0524838400787fe00742018035000e07f489d9135109619cc211908d050a2a7c0488f290d722e7c1e6880f066107f603e803507fe00745e186932266203c47686b92259001e01a801d00fa20048b8800710c6204c3b781fd0402073c8104201915200744698649205107f601a801d00fa20048b8800710c61dbc40988a911a6192449b86930b6e07f40e7901c83fb00748aa84e10df23cf20e7c6b91639025e03980c1012e073c10081fd13ee40ba100c9f720bd07f600e89f701aa2c0424d832b20ed073e06081cf13ee2faa0e7c1cf03f327dc54741cf8d7616ec4fb801d0d2641c41958117805a0354129409781820ffc00e803500fa204c47688d31152025c0e78649022e424c58f9098839f482c8984117806a01f43ff832b13920c2c1b682ab0217455c58f9158812f01f45e185650d26272418589672116425458f909080e7025c36d8072812f01cc04b80ad0879025e056809700e6073c25181f903fa10ac15f844d01b20c9c2838695227e454c83483e917a610b4179876506a60dbc02e8bf1085a135c12f81170c023ccc11182d702160a144d841fd8d7a46da0fcc3fb2416128c4fb84b9089a26341008bd2839f025c03984a307f6073c3448a70839f01cc04b844d064e10b417982f506b61a548a6807d0259045621682f305ea0452096c28713c5025e07d8096822b0d6c0fe409780e610ac04b8699150a0fec0e7920b0229025e039842b012e2a141fd842b0d06295c09681cf807201f4530887d05320a1c13d891b22e904b635c84af101e073c00489d9085214b43538717048208fc18f82ba822b10ac239848303f1025e34c807380e6025c7f78015015a39a204bc09700e609e406ac11501a9025e1fb807380e6025c07d831a812f01cc04b80fb07c1025e4568097025907fe31b81f083fb23548bc82a517dd072e1b385cf100e4994490875480e722b403986fc82df44dc891906100fa0aac01a88130ffe225453484411182208c847887d07223caa039c0fb00e502c64d482ec80e702c40968b4300e602c406a812d02de11d421b85cb0d262f7474e416fa226440c88c89ef1d3d04b6970844f257a0cb431c932d083a15042c340b1812e03ec0588b4281f70c9c4e640b1812e02c407d812d0292414a096c6930292414207dcff9006a01f434984e1126e2a9c78d40b1812e01f405880fb23a60c941d840fb850e052482740b19672) (ReplayFast.packedGroup 6 0x2ea063c0c7034e061c1fc884904fe22f410141cf8eca0bcc0a9892303ca0dda0dec29f0c1a125a0c7c08f0596174c244417f8d7204ea0b8c00100161b120acc9c125f21a342a58479001608b42748aa108b61f0c3234125804a03bc34781c1060e0b5a045c08b23fd04460e0820b056d03be134830481b314ec061c079143d013e2e5804e815f021c3a6402385ee1a5c36a400b8046002c0b882fb05fe00940fc868b17c207f41f48a7c8017008c0fc8be114fa1adc345935d001602bc9a683e903f902c617d8bfe815f0bec0e882ee80a31a2c1cf934d07d20cb2011c02307fe09040fc403f804a0802011c1f900a20e8c011830302222bb4057803f075207e46ad828f045a200445d869b0d2e268c48492330fee455a01fc1f900a2044401f40af83f2008c1818aed00a204444408384807f2f2453e4023815e03bc53e80af01de0a7401181f9015e0364531827f01de021405880a306b6073c8b88801007e2aaa058c1f915da0bfc342839f0185008e0fc80af00a2008c57682ff0d0a0e7c07780b1079a0b5c09240b183f20364028802315da0bfc342839f04da08b40ac84a905ae0ae4058837106461f741e4415981de049634e829481b32bb417f8685073e1724061c3e905ae097a057ca41125e036414781f907461a140288159002200a401286e9269a0fa41ac84c9037a030c0578329014606b423282fb043a08641c8835b0f1e1e642d3857f00ba105c30f814b00c607bc38d812505ce0a9413e887d0662201a061c6970462202c06185bf043642220acc159035a03b20acc0d9051e0e8c34b823103f21a5c028868502fe11441358801100a22ec8d7934d031e0fa402e826705ba089c13f8053038247cc3af815906b6134417980ed08ee0d7c7b4417f8836096422780ec82b31c8423690911dee127484440d983f20e8c11685c903e205fc06c801100520094247869710161a7454491471446440206cc1f9074607c4937831906720fa402e82670d0a0144113815904fe0b7c0e0883d0ebe1ab43ad80d90cf61a5c1b641f183f2172404281f100521a5c34e82ed046300c411842ed8022201440591af1152408c7fb8649200507c60fc926f06320ce41f4805d04ce17243428051045a089c16f81c10d5e1ab43ad80d90cf605640f8925f16b907c641e8697087e021440588a920462ae47fb4159a4de0c641f48685067201741338227038217241ba834d06ae07c42ee815882230c0c342811112621dac1f082ed0f7a2bfc3c78837079619c402e826713d50566342830f00c605641ec43f18d0a099c11382df08ad0fa61b8832305e50f964458f4a85db0dc419182ec87c3002c0c743cd86e20c8417943918f2a0bca1c2ca7d179248ca187c66b08b609620fcc1f9152e07e41c8830301da001401082f106b60f6c8f286971cde0c3c1c2901c876300a40024391872203bc0764391874603b41c883cd07620f6e0188852879b01dc8f243b18d2e20f47fb88e720450ea60188232866300fc0188b32802739a40098ed88187408c73790031fee030c7de41f9925e0ea41818391040a0f6c1d1800505e20094010835b079a2dec198803f006200ec5868e411cc239cc0d684950b9639c40fc88bd123e30f47374331a67e0d2418182f1076a0014012801107623b8c24a835d06623f321d8c3b100090f3618182f106b600140108011010a09fc13d9171100200c401d8e73010a0c0c178835b04fe09ec43e918f267e0ed400280250b962adc5a98edd079a3b421edcffb00a23fcc00280211cce00c41d843cd8546065a1d8c5cb06060bc41ad8011010a2004224891d0a6a23a43c343a9925e03b41d183a9105a1a5c813853b010a277c077888087530e4459143a380a222721cfc2fb121509ae34282fb04d608a21c8c69d17922aaa1b6d25f1f3907c617981a303420c8c04681f086af15544938428869b244c4b78428865b1a2c196431b8fca0c6a19cc2ff14290cc610c8267142a0172196c05d032e082a195c3b705ad0c9e18e80030bf2171a18ec5310ab206aa18dcb5707e2156a175c00317550b5e02e81c104150a661b782f280a31a7434b8050852b3b6400d8fee84bf00841368a6315da228412f8a4706a20592050c08d01fe076c38740238142008a0d4c4eb0352040c1e183f284f3445450d910082fb1ae4257817c84cb00a41b142158bd60eaa0ebc21503ad097e11388a1148e019a12ec5cb22b5094e26b84dd21f506fe2e581be8487064c8c7801b092a1b5c5a942418d764d72119c69b15f1086e40588a911a6398c3248493148508060e0822683fb065c2fb41f98b9646620e7c28f04f5072e042809683931a6c89d40a78032029a0dfc07904c906c60018acc8357000c1ed4175810e17920b7c7c50671054635b8a78802f005c2e04149883e3f4a0a3c003175905062308a8e827f199424c413d88020a52094c0432141045e0a88072800f08140034043808601ca08ac289170d042e00f81be81f701cc41440f18d7616ea075c68d075103661ba873881ab188c0bd40b18cea03c204bc5cb16fe429203fc401102d01ce0598007915a001c53f8699000d016600182d10d72104434484af00122614276813d094d001e02c8007115a000c8034059800e1a4c028c0032005001e07d8007012e06aa003c0510072025c0038073003a12ac03f80590899)))) (q (q (ReplayFast.packedGroup 6 0x48b20bdc2f30642028c04182f1080200ec006801f003a0a6c04c869921e23d14180863b023600de01b80930a2603fc0c084a082cb0ffc0358bd305e20bcc200803b07fa427c0b280a302f50596200803b07f60ffc860801d07fa43341a3830b001a24a42b189671e8a046c0b28175877a0efc07f416587fa0ffc200803b219a24a401e83fb2182007417a8a5300a60a3c0f7917880d7008c03583ff080200ec1fe80a195b24332035c401007619ec03580231e8a01f407d83fb07fa003405090c3217e135c0b290c50d320a1c8648175140222f446091af101a09ec1ad80a3062240ea0bac5b70b96432c1ba85c90fd1059603584010076008c7a283fb07fa028485f84d70072430c03e87830906471486585b7162e0dd44cb81648143100401d802307fa02847ef41658cf6148c4e3826081c3137486940a180d603ec00e84010076008c7a282c9080200ec03580231e8a03ec03e800d014102fe20083fd07fe0afc2a8895a814300e400e8801073a4392035c06b07fa00341ff801f0236460407f864102ca05d41f6806b001a046c07f81e1230219041fe83ff003e0bc405080e1017e032a0bac06b001a046c07f81e1003e05d4178899700ba06dc1ca80ae82eb01ac006811b01fe460432083fd07fe007c0b2c18b02ea02fe28784f080d7100401d80bf068602fc200803b003e01ac15a805d06d206dc2ec80ae80d7100401d800d003e0b5409382d300ce01ac065922f02ca16cc30e82b90a2e018c0ef848d054a100401d83fd07fe2a6c268813710062ddc27d835b035213d40bd41a987fa29f205fc3bd053100ee33c80bf008500d601a803b1e89057e1a0888d02be0f4c12641998d0a0fc422b82d9141105ae335877b02ed0556181825b265e0f8c1388bc682574cfc12d831f025504fe0ad80728137152c97c89c108b61cfc09f8646808f4ac444f877a8067000c0cc803300e60fd2019c199039600cc0238f728067072c0cc815500063dd401e8f5b006639440108691043e150c2a3816b08ba109428d8982808f072c0cc81d102aa000c7ba803d1eb6100420181a90af60eac9ad809b248e011c29e41a9839606a20e8c1cb033205540018f75007a3d6c10a83808137026c29941cb8d0a26bc0aa8003017e096c5028209265e4d9c01282a5077a0aec16c86af087e0cfc7c88f810cd23b120aac15503961a140394155800607440fb8f81039601cc4d78f9102aa3e3405f8881010a2e520fbc1cb03e3281403941d1839622b4280415583961aec0aa41cb8332000c1fa41a9800606641c08f748333002c00080fa811302243a441958a6a084c5b940d3a19e279486a40b1879a02c40cb40338066034a0bdd0df0d3243320bcc35106aa08a20b0c34716d905564d3822100e505361ee831702c2053c481814a821712bc2a1838881eb03d42ab853081eb14c42998559052503a61ac858916e611fc4bd406f808601cc04786c10ba6177c1658ba314ee04ec25889c9144201bc02a80f5047d01be07f823b00dd0356046810281a700b47ba40cd90fe02244ca84eb0ade10e410381f70a3e262424281a90199026e2f0814c812f00e401a903c81270f9c16d865e81170fb416a84a8806f198c2af811b003e058c246865f04fe042a018cfe70d2a3f7a011c023040200dc00a824900620f5c03e82a7146e034c38440378746008c10080ed006e08cc315807d0d2e1a6c56784d106c21574000915d045a065443d9235173e452201bc3a300461a5c10080ed0116024c00e8001012e026c01b807d054e23b406a81d5173e3ada06ac3fd1d5e452c303817a813739745cf8f9c812f00740d6800107fa021404b8037054e1d7c46a828305020d6c17882f522f2091c06a80851d7a327464c89df17ca0d9465185390a6e134c26d8656812f3ebc5198f62812700740d68697000206547658155012601f447681d51e6d024e10d8e46811703b4100802307461a5c000842b032a025c07480930136075420a82870ebe0044045409b88624402049c09b1cba024c7c340e98a123c6a04bc69703320ff4234808501d200dc0bc85cb174e025c06a8e9c83333af43c6911482f311a434b842b0a12086c58c40e981363b2a069c8d505ea21ac1ad93430471026e1fe80d30f1a026c22c8f8316de3d9a069ce531cbe395c01381ca80471a5c34d820101da034c01184eb0332265421c85a501d2409480e845310fe0a1c10386df143103a634b81951dbd008e06980ed040203a40bc801500621a5c34d80010046452410e915c804727543fd8403002a00c400080030e12202c17a8a2310aa008c12e914681d308040698015006203b434b80e903a214148808085040507460018505220d03a600a8031000203a40ca86971e5a087479f40d381da1a5c06984eb159e39ba069c201000203b41058219003a07c41fe888b01a607441ed8e73043b021450d41f18d2e00040f8819504373cb43fc8f3e83e3086434b8eaf03e2391a10cc69707fa086410d878d0136440431190888437086434b85051d39086634b81951e364c1c156420b81da1a5c100800301d2224475940e98d2e065407441f18c9607c2063c11b003e021c2e88367018d080e000869704f1080600580b2832b01dc0ca8235046e07e614292ec83e321f4433828502ae246c8b141ef848a061a0e8c3e51cd5061e00e8b37067a) (q (ReplayFast.packedGroup 6 0x9e0018060802300440138362802b005473240118a9627042978bbb0022116c32340118d1a000c1b189c10bc2269c2a5936b00522eec52a8a39084213142b386cf0902045c7ef868d06c600a451c89a70a9610845dd8a55098a27042b3936b0bc21b3c2408117091a16dc0088fe1051e11bc73289bb118101a6001817100061a742a592d302b20722033c07703f1018653e8a7a80bf0d6c4a240538bc6078c933404980062dc44194041892a039499983ac807b1ae425786511222027c031845f021500ee14383ee80730c8c14c400d801a222a00fc01f001a003a01bc1a303fe0672006c01f012a010433c83fb080200ec01b8205001600341348179121e03bc4858067017202f41ac8b7306a625244a0896d12ae25fc30585a102bd003601b800b080200ec1fe83ff009200e42c4847f001a3d1415f83fd07fe024c4b9400d87fa0124200803b006e002c01c847f0b1200f4006867b07fe014c1e283c3076e022c02f86330192260202fc3fd0092100401d8037001600e423f85891522046c01e817512c2014c1e18951026a250c04583ff02ce13c2029c099230100e601e8049001a00e408d805f01fe0784029405f8072046c01e8175006e0ff41ff83c501161d9c1368713026e2cda01cc039006e002c200803b00be3d141fe83ff057e0ff41ff809312b5017e200803b006e002c7a282ab1fcd00f633c80370016100401d83fb024a070416b80bf007a1c9c1ac8b7300b7257414b8964809319e401b804904da00fa024c05b006e002c200803b07fa0ffc02083a100d63d1402f81dd03ce0f0c1df83c700920284049895b12f2257c4b98757055643b2024cf45026210041fe83ff15820514245858f0b4e024c4bb897912be24fc3a8804880bf016c20083fd015e02ec03480370016100401d805b00d63d1433c83fb07fa0ffc00f832102a6017c0a5847d044e01842c180bd0cb2154c041809312d225ac20289708177016c0358ac10642054a034c0370016100401d805b00d63d141fe83ff00d2054c1de82bf07fa0ffc065406980b6007c05d81630b4a01a205dcac1006e002c200803b1e8a0ff4006867b07fe2ac42c18631018e032405d80cb8126256c49d80db129d03263d181a50b29031e4ba895301ba24f2035c11b03ca05d40a9806b0b52052a01ec0370cf2007c0e082d7007a08aa02dc0c7011602641ff83fd018e022c389811b006e100401d801f00b603240ba8153026e09b459b40c98cf200dc200803b0221031e1fe83ff057e100401d8679006e0ae40058f450126256c3a58131040a0104136803f12aa0cbc161824f12be08bc43640bf806e19e400f81c1099a0b5a05dc679006e100401d8727065502be1e080af02a6058c55840af878e0f040a540a187fa00341ff801f09e6199428a850f0735016e1fe800d07fe0f0c07980fd0c82016c21384f281330ff41ff82bf02361c4c006801f01fe1904278866b0a1e14442af928b01f1022e200803b001a007c08d918102020f0c15b85131536022a04bc3fd07fe03ec7a282bf0572020c00e8093017e256c04b82c90556434a04bc2a921b9024e04980e12199024e26f84d721b9020e15c83fd07fe0afc7a283fb21821d64129895a80f710041fd83fd01d101ae20083fd001a04040a986390b05014e20083fd001a046c52980ff02ea0cd42c24039880200ec15c403780460ffc200803b1fc201ac5e9803700a603ec200803b1e8a007c041814d00720fec1fe85cd00f642fc3c187f480f700e400e8099080200ec1fe8fde8073100401d83fb07fa19e400683ff003e430c867801d21b6135c01c807b0fea202c2ca88c106d60dc493685f300ba1234871862503b2484a041cf4500f60d6c20083fb07fa00341ff8929012e071c04190c3219e436c00e84d70716060c3ff88c1034e208c93680e7091a0322041c3ff07fa0fec1ad89290142173438f882f003a42fa029c03700d6003400f805307be02bc04984a10a26020a049c11b001a007c04940af806e014c03582ef04de0fb41f3811b07fe0ff40068b37015e088c8c080ff0c82144427840af8236007c32f4083823600340a18a5280a7014c177808306960d242504083876a007c087805d071e02ba029c11b001a0e34029854f07720172029c351069e128201bc06b17a6100401d801f05e60bc41a380bb0252031c7a2811b02ea00dc02e8395007b0e5c0574037880200ec0638f4505e6046c0ba83ff21b6020c1fe90cf07f6430c1788347001a00dc4948a53061a00f40298186806f0f9c08d840100760fec86182f3001a007c01b40c7880200ec1fd90c3003a0ffc86d83fd219e135c01c808305e20bd4200803b001a19ec1ff801f0ea61fd48ba88c10b6e165413f926d0a46123409380ca81770bc417a82f300d62f4c200803b07f60ff4006801f02ca020c2e680c71252034c0bd90bf003a02ec7a28035030a0d74067917481770d1c08d81750176294a0bac00d02e905ee06984010076031c494806b17a605941fd8695074e431a069c40100760ff4361909c818f01ac5e98165080200ec1fe80a3018e2c1484e40c78146100401d83fd02f62b5a05dc3fb080200ec1fe90bf003a020c17a83ff054a014c05d80c707aa123486c90d1066e034a0bdc2f30642028c1788347080200ec1fd817b21920a3426884d71e8a460402985610fe2) (ReplayFast.packedGroup 6 0xddc1c9874100c208fc15280030282067c46a4061810e278435288410f5d012e03989af05de1d9417982fd01360ddc438823c804f22b44d7800308f60c9402581cf070e0a8c18082f3004e2d941bb405580b600240398d5108d222b44d7805500a60c941be405580b64dd402a805b115a00240398d5100de022c18e85d70bc6018c53b80471725015602d807300de00f400188ad135e002420086c51aa200342068087037209145ba81d9003a026c11d8764803b022c18e85d70bc6018c2c78469000613c42db816d020e17140c682f105ea083c433918f1402400c8cc84fd0d261c0c38384d91bfa299c15e8b2a8013016c004805517a60074234800900c20bc44d7835b0006021445681490d8a01a4152823f048a0d140e24069a01217443a190030f9e401a030c2f1135e0bbc18f8377071e11ec456812b2512014a02ac05b0012007423488ad080219fc4fb867d00aa4cec095825b00a6115c369817280ab016c4fb8009000626bc0398bd317be2c4c4e4831f05d203dc0498bb30d8a01a476c8367050a16bc55d8a0302663ed2029c9af064d00269ba801d08d20024039806f0802497c456809f07ce2854180876503760da41ca8399008e014c0308055047619fc5c9845714ee16d202ac0d50dc604bc02a823e80c311a400184f10e2a018204fc00900e601bc046803d115a017404d809f05e2028407f812103d502861e785c50355027e11f800900e6027c45682e900a601bc01e8003241e0c4c17080d509e201864d7800300c2143c2978a6f0de5027e037808d115a0bcc3f7872f05c2135406a85c5028d01be01e847b064a0de40ed81610eca10d2004c03d13ee002201ec36f242900264d7824b06721a2c99d88ad032e0954112817300120c7404585d7098e1bcc4e48291047d007600e817f00790076001801d115a2f1200ec01d007b22b413a401d803a000c36286b9044100764d78003000e22b4047803d138a063c03781410d72023c00e86c080df1ae4003808f0d8216dc4d78205007a27142618ae5115a000c5bc8131005601bc06b84870d9e0a942468109013e0a148ed8b6a813f3cac794846b1e4900761c3801c80c319742de401d803a15b44d38003013e073c1928060813f174c2ef801d0ada269c240803d1746053c197831a813b0094104409b85620acc02e40998066235a04bc67f096d00762ef818e800300047f64017802e007407d404b879e15d40254093879e07b2045c65d0cd60baa041c51d0e3900ce019868504b6115c584816b269100ce342803313f62c240bb40178876003400b407f803e3f92018c0311fc501ee2a287450b4e14ba019c257006501e674992cd208d01c612d819880b3000c5de403d807a0162035c00b1fc10196006813e808301047f24031800600c202dc0031fbd015e0058fde80a3002c7f1404d8102112a01cc00b1fb900de3e18634801329bc032853080032bdc33f86b700ae2c5c937834701820dd4004806b04ee1e741e08001006e0e5407b82df061205440eb8212806f1bd437785190fe5000693786b706ea2c5c1a3800904ee1e741e086b7102a0dd458b926f068e076435b80570012010c06086c50002065401b82b70c760d6402d867c806f1b1400083470d6e0f9c18487b90ca6127c3ce84bb05b20b949b089bf2336025a004c04d269a356c00586b700ae2c5c937834705ea03041ba80710072028c028898d17c201740cb85b11fc201ac7f4819507a216dc2f48afb0012065c00583b316fa12343d2807880130b8c16c82e50e32089c2788009020600da03cc46f0d3e01fc86140718d6e4d3458b926f068e01c490b819704aa01ea038c0711ab6002c03c407f916e23843968fdc80e31adc02b8d5b06b24d3458b926f068e03041ba91b9079a02c40b4805d00fe2f84038407f85aa01ee374822680e3002c7a28195057e024c5c08b4b04e62f62026d34d162e49bc1a3802500e201341e681fc809b01346ad934d001649bc41d921700f301ec9054071804a4d3458b926f068e00e40fe406b8d6e2c5c937834706ea271c3d187a10d421efc3e083090d1601ac0e1802503f901ae1ba81a303420234321815d01461f9a02bc3750e7617bc07a87a0803f01ac7d88a3f1f9e000c201801f1daa0a2c20c8056803f124c2018783003e3994017849308061e0c48a401f9122007c01a89da80d710ac0358fcf00063f8c0d68feb00e2021424983ad2666264a038c0031fc6172c0718fec80d73f7c020c3fd008201c403c800f004a3b52020c0031fc6124c201804116e6101a020c0031fc609c476a80410b9a172c7e18d5b1fd9015e7ee801b00f23f8c7f48b730536030c7ef403393f61ab2013cb5b0b1500460088057004d0046132854b0a6214bc008877d000622b40398bdf0a82064401985f880af09945fb868d09d21dc404d403385a20e0c01940118a9600441328057022d01a6001900880af027403940338d1a152c02b807e802301a40088003154a4362008c06917ee01ac2a5936b14721a3400180110066020c21f885b08422f4c03980d1091a3f843ec8fde8107020c00881f1002200cc04c848d000606bc7ef813909ae022a04cc011006601ac2a5936b00064be44e08c5d0aba16dc5e980731fc206bc7ef84d708664624578408b917222ac219855d25f1020e008806b03e23f82035c54b0da1))) (q (ReplayFast.packedGroup 6 0x2d4c7f48535117a0c0c0d9891f00be0bc2003c00300a100060098015001e000400380110a0a3c32008c1e900023b52007c00f00623f8404280111fda08147f48fdd002e29d2007cfe1040a0214008800f0f063f747f3801905e20bcc49c8fed00620c8c55e89df0e2e14d42048aa108a600dc3fe4019802228fc19982e900b100060078031002a00047f08077003223f45b54019803201dc14280151fc200743838fe6803b11c48c7801c80033f842e685cb00022f4a00ac1d5001d0046015800d17c2003e7f28007801e3f7401586bf0022001c7f08031001a1a0c38892bd03622f4c25691b7023249bc35e400795de0054015800d000e0a1c0da878d0f622d749064015805623dc0064007810a01f47f088f7000d0046015800d002208140e9401180560034008878d00290046008801f1fc2009c03b807d000e354491a402780560034143844f1f622b8401a920c803f0044018802b001a0a1c1028085003a2344075807901c63fb45f48fb0802300ac1028feb0d1a00341fd867d0d7e199c7f080e30d79003e00f8fed002200c41028403002e00ac0068fc30102003c1b38fe9025a0bd402c8a3e803f00ac006801100620a1c1028403002e3f0c00f80811fc20074078804080230a1c1028403002e00ac0068011003e3f847f386931fd606b40668fb10ce63d12008c0111da90076433887d240d004610282890806005c008802b003a219410882f5004e23c440683eb02ad009e4328211041a0cec24e88a3126a01dc36682cf008a200200ec077093a207c8b888e303f602940548cd902ae1b34365850d058a0dfc1d2801d01562abc19d91dc803b12740fd82c50a1a01dc56188f511fe221c44782af15be009c22381930b2e103a008c0950d7e12741028403002e00ec015800d00ee00747f081151042064c05389350022103c21f850b0b2e2b842238f45116a0aac308810d10ea019c43b825110c60cec108401d80ee00ac006849d11264c3c47786fb1565004e015800d81da000c00680431fbd003600680131db100360018fff001a3ff402b824b0052015c456801d092a006c36e90052012401c51285711f8a46e47da402980ae0074027824b200900760058fdf1fde22b499d80130d2200a41d8825b11ae115c4f582df01ee0c7c9b34013801602747ef400d808e000c006800b00590036005800d1fbe22b4803400d8e96003404880130a6a015c99d86dd1fde096c342817d236a27ac0b980710541004e984801d009a004c3a5814080273a444698b31005e096c99d868526ce0c7c01f801317363b62006c00d1f8901361929366801b0034023c00b04963f7a006c00b001a3fa44568ad4801b000c005800d005b0b1c867400d803a011c440800b005a3a3c0068fed00971a1452b402d803a39a400e804700962204006802c80971aec110402d915a2a32006c53b0102173c25a836715320bdc222844310f2487c466802d005e1fb43d49171123a1d3c00683af03e9011e0238fef00163f7c01488ad0131011e34586b90f2d00765688003003900860108e6480832aa47f4403d808201fa015c4631201009e43e886703e62e740ab8b6b06760dec1d287ac803b056c02140118816073421f8ae11e89003e143804c801301c402e400380061a740018aa3115a037a001c0030012003c9b38116801322b40074003801e22b40078009000627dc18a803d00e62f7c0088065015a210c1318599054a0074023804b018a336443e80b50486062404789c501160bac38e8a770d6500761318843015a019418f831517be01744fb80090d020be455e816f0b3e2ecc091807b0d7a01b44e280628023003c18f8315007a01cc5ef805d13ee002400e80110d020be40c88abd02de167c049807b0d7a2b9404784e50056040408f80b70966121200ec00f062a00f40398bdf063e27dc0048003008e007434191b71aa2012c55a8027025e014c04987af00aa023c588814680a70024160813d0d79009e34180090cba116c0d58ac70d561094978852101aa035a00ec00f062a011c01e807317be27dc00e808b0012000c38e80270d650076001800f062a00f40398bdf13ee0c7c02986770012100420681bd174a091455a805b02760234362801d0311016e001800f13ee1b1405a8141178a02040cd8a2f20061dfc0048003085d01560828107010e085a029c0470012012c55a805301161f7a029c00314ee119c288851f0cba03545af404b88ae020c358403d8012000c342815b04b6055422b8047006605dc0b9851d004f29dc233400f80062b42003c0071e890036313862f0f1100260048023115a00347f34009957e0022006c6950013008c001805b115a003c004817f03110026007805b001222b4001803d001a0b3456d400d80e600340138d51115a26bc029837d063a0c5418f85d303b2025c4d78b970b360bc2013c073135e0c94013837c807b002402d88ad02562a5c089804a801f016c00488ad08d2003c0958373022600f4025c9f700a5003e234805b001222b40398055001e00f4037804b06d2028403082b101360c541dd4061810e000c07f8107023e104c0a3404b807a2f7c31d400f80aa016c0048073010e0034013804b063e003c31d811d05621eba007c05b001201cc006805500960c5418f81d908d222b44d78401004e0a3c3438087001e3544206835b05d2) (q (ReplayFast.packedGroup 3 0xbfc00440078166001409588ad26761a2c12d932f26ce115c18f8291032e0bfc1124005800a00e405940058166002c0078fed000a012c03540058166003c008800700163fb40028d5b1fd200ac00680d9002a0124786401587fa0222002c00b002a3fa4002830304e20bc41ad803d1f86008476a8075001900567e187db1fc900460058fed00562f84006400f800602cc005800f0a6a2dc47f3868f06061d1434987711fd5003e007806b0016004476a8fe7003607547f2849d081e064c08a4011801e2a5c035400f8006002c003800f1daa0094015800d164a09c47a28b73010a26f426e8fe6801f172c005804f037e) (ReplayFast.packedGroup 1 0x46000c00080048007001c0018042800f0814002c013000a2f240594005816600140038155115a00cc456933b04b61a149b38225063e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37429 : (runProg 6 (evenMask 217) (s37429,get4 s37429 0) p37429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h73 h74 h85 h89 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R (R Z7260 u10 10) u74 74),(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5788,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),Z6600,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3528,Z7416,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1096 21),Z5142,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1912,Z5976,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6775 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3832,(R Z7744 u119 119),(R Z348 u67 67)⟩,⟨(R u89 Z1340 89),Z5287,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2038 48),(R Z6156 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,Z6951,Z2797,Z2797⟩⟩,⟨⟨Z638,Z4676,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5559,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2235,Z6340,Z2235,Z2235⟩,⟨Z3109,Z7128,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R (R Z7285 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z929,Z5051,Z929,Z929⟩,⟨Z1759,Z5813,Z1759,Z1759⟩,⟨(R u48 Z2402 48),Z6648,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z263,Z3633,Z7494,Z263⟩,⟨(R Z1145 u85 85),Z5178,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1946,Z6018,Z1946,Z1946⟩,⟨(R u116 Z2670 116),Z6847,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z385,Z3871,Z7774,Z385⟩,⟨(R u89 Z1398 89),Z5417,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2076 112),(R (R Z6200 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,Z7002,Z2958,Z2958⟩⟩,⟨⟨(R Z667 u73 73),Z4769,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨(R u48 Z2261 48),(R Z6388 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u121 121),Z7153,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7325,Z141⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5069,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5846,Z1822,Z1822⟩,⟨(R u112 Z2436 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z291,Z3670,Z7589,Z291⟩,⟨(R u32 Z1203 32),Z5220,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨Z2748,(R (R Z6884 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨(R Z538 u9 9),Z4096,Z7801,(R Z538 u9 9)⟩,⟨(R u32 Z1430 32),Z5476,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u10 10),Z6242,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2994 u121 121),Z7034,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z721,Z4837,Z721,Z721⟩,⟨(R u96 Z1605 96),Z5686,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2306,(R Z6434 u119 119),Z2306,Z2306⟩,⟨Z3193,(R (R Z7186 u10 10) u74 74),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z185,Z3467,Z7369,Z185⟩,⟨(R u116 Z1024 116),Z5106,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),Z5872,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),(R (R Z6748 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z314,Z3760,Z7611,Z314⟩,⟨(R u96 Z1244 96),Z5259,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1997,(R (R Z6102 u10 10) u74 74),Z1997,Z1997⟩,⟨Z2775,(R (R Z6915 u10 10) u74 74),Z2775,Z2775⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨Z1476,Z5507,Z1476,Z1476⟩,⟨Z2203,Z6290,Z2203,Z2203⟩,⟨(R (R Z3046 u115 115) u121 121),Z7060,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z764,Z4888,Z764,Z764⟩,⟨(R u96 Z1646 96),Z5731,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,Z6560,Z2333,Z2333⟩,⟨(R Z3258 u119 119),(R (R Z7219 u10 10) u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R (R Z7264 u10 10) u74 74),(R u65 Z20 65)⟩,⟨(R Z904 u17 17),Z4978,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1734 u33 33),Z5795,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2362 48),(R Z6614 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z225 65),Z3564,(R Z7449 u119 119),(R u65 Z225 65)⟩,⟨(R u21 Z1105 21),Z5146,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1922,Z5992,Z1922,Z1922⟩,⟨(R u113 Z2554 113),(R Z6802 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3854,Z7752,Z353⟩,⟨(R Z1359 u74 74),Z5298,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2047 48),Z6166,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2807,Z6961,Z2807,Z2807⟩⟩,⟨⟨(R Z644 u9 9),Z4736,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5564,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨(R (R Z3131 u53 53) u57 57),Z7135,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R (R Z7290 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R Z933 u81 81),Z5057,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1763,Z5819,Z1763,Z1763⟩,⟨(R u48 Z2407 48),Z6684,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z272,Z3641,Z7500,Z272⟩,⟨(R u21 Z1161 21),Z5186,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1953,Z6026,Z1953,Z1953⟩,⟨(R u116 Z2674 116),(R Z6852 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z392,Z3875,Z7779,Z392⟩,⟨(R u89 Z1402 89),Z5429,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6216 u10 10) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7007,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z4779,Z679,Z679⟩,⟨(R u32 Z1576 32),Z5623,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),Z6400,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,Z7165,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z158,Z3446,Z7331,Z158⟩,⟨Z992,Z5077,Z992,Z992⟩,⟨(R Z1844 u52 52),Z5855,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2458 48),Z6729,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z295,Z3679,Z7595,Z295⟩,⟨(R u32 Z1215 32),Z5227,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R (R Z2755 u50 50) u53 53),Z6894,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z4164,(R Z7813 u119 119),Z557⟩,⟨(R u96 Z1444 96),Z5480,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6260,Z2168,Z2168⟩,⟨Z2998,(R (R Z7044 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z736,Z4854,Z736,Z736⟩,⟨Z1624,Z5704,Z1624,Z1624⟩,⟨Z2311,Z6444,Z2311,Z2311⟩,⟨Z3207,(R (R (R Z7198 u10 10) u74 74) u119 119),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3496,(R Z7379 u119 119),(R Z189 u67 67)⟩,⟨Z1029,Z5116,Z1029,Z1029⟩,⟨Z1871,Z5934,Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z323,Z3764,Z7617,Z323⟩,⟨(R u89 Z1281 89),Z5263,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2014,Z6112,Z2014,Z2014⟩,⟨Z2779,Z6923,Z2779,Z2779⟩⟩,⟨⟨Z616,Z4560,Z616,Z616⟩,⟨(R u89 Z1498 89),Z5524,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2209,Z6300,Z2209,Z2209⟩,⟨Z3052,(R Z7078 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z771,Z4901,Z771,Z771⟩,⟨(R u96 Z1650 96),Z5742,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,Z6570,Z2337,Z2337⟩,⟨Z3264,(R (R Z7224 u10 10) u74 74),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3333,(R (R Z7269 u10 10) u74 74),Z35⟩,⟨(R (R Z908 u17 17) u50 50),Z5007,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1749,Z5803,Z1749,Z1749⟩,⟨(R u112 Z2376 112),Z6624,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,(R Z7479 u119 119),(R u65 Z238 65)⟩,⟨Z1134,Z5157,Z1134,Z1134⟩,⟨Z1927,Z6002,Z1927,Z1927⟩,⟨(R u113 Z2558 113),(R Z6814 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3861,(R Z7763 u119 119),Z360⟩,⟨(R Z1383 u25 25),Z5306,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2061 112),(R (R Z6176 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2865 u52 52),Z6969,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z653,Z4751,Z653,Z653⟩,⟨(R u96 Z1548 96),Z5579,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6366,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,Z7140,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,Z7307,(R u1 Z91 1)⟩,⟨Z942,Z5061,Z942,Z942⟩,⟨(R u51 Z1785 51),Z5830,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2428 112),(R Z6694 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3656,(R Z7542 u119 119),Z283⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z1957,(R (R Z6036 u10 10) u74 74),Z1957,Z1957⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6864,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z512,Z3879,Z7789,Z512⟩,⟨Z1406,Z5445,Z1406,Z1406⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6222 u10 10) u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2984,Z7017,Z2984,Z2984⟩⟩,⟨⟨(R Z694 u10 10),Z4805,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1581 32),Z5652,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z6416,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,(R (R Z7175 u10 10) u74 74),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z165,Z3452,(R Z7358 u119 119),Z165⟩,⟨(R Z1014 u52 52),Z5093,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1848,Z5859,Z1848,Z1848⟩,⟨(R u48 Z2466 48),Z6735,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z299,Z3704,Z7600,Z299⟩,⟨(R u32 Z1221 32),Z5234,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z6082,Z1977,Z1977⟩,⟨Z2763,(R (R Z6901 u10 10) u74 74),Z2763,Z2763⟩⟩,⟨⟨(R Z563 u67 67),Z4232,(R Z7828 u119 119),(R Z563 u67 67)⟩,⟨(R u96 Z1451 96),Z5487,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6268,Z2183,Z2183⟩,⟨Z3006,(R (R (R Z7049 u10 10) u74 74) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z740,Z4863,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5720,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2315,Z6536,Z2315,Z2315⟩,⟨Z3225,(R (R Z7205 u10 10) u74 74),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z194,Z3512,(R Z7392 u119 119),Z194⟩,⟨Z1036,Z5127,Z1036,Z1036⟩,⟨(R (R Z1897 u33 33) u53 53),Z5954,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R (R Z6762 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z334,Z3817,Z7630,Z334⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5267,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2024 u119 119),Z6130,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2783,Z6930,Z2783,Z2783⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨(R u89 Z1505 89),Z5538,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2224,Z6316,Z2224,Z2224⟩,⟨(R u116 Z3080 116),(R Z7091 u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z775,Z4906,Z775,Z775⟩,⟨(R u96 Z1654 96),Z5746,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,Z6581,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7249 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3341,(R (R (R Z7274 u10 10) u74 74) u119 119),(R u1 Z41 1)⟩,⟨Z923,Z5019,Z923,Z923⟩,⟨Z1755,Z5809,Z1755,Z1755⟩,⟨(R u112 Z2386 112),(R Z6638 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z251,Z3618,Z7486,Z251⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨Z1934,(R Z6013 u119 119),Z1934,Z1934⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6841,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z379,Z3866,Z7768,Z379⟩,⟨(R u89 Z1390 89),Z5310,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2070 112),(R (R Z6184 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2882,Z6996,Z2882,Z2882⟩⟩,⟨⟨Z660,Z4760,Z660,Z660⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6376,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z7145,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,Z7318,(R u1 Z101 1)⟩,⟨(R Z957 u17 17),Z5065,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5834,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6704,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z287,Z3663,Z7559,Z287⟩,⟨(R (R Z1197 u85 85) u119 119),Z5208,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6876,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3886,Z7794,Z522⟩,⟨(R u32 Z1420 32),Z5460,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2141,(R (R Z6228 u10 10) u74 74),Z2141,Z2141⟩,⟨Z2990,Z7028,Z2990,Z2990⟩⟩,⟨⟨Z706,Z4817,Z706,Z706⟩,⟨(R u96 Z1601 96),Z5678,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2300,Z6424,Z2300,Z2300⟩,⟨Z3189,(R (R Z7181 u10 10) u74 74),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z181,Z3458,Z7365,Z181⟩,⟨Z1018,Z5100,Z1018,Z1018⟩,⟨(R u116 Z1854 116),Z5868,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2472 112),Z6741,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z305,Z3715,Z7604,Z305⟩,⟨(R u96 Z1236 96),Z5248,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨Z2770,(R (R Z6908 u10 10) u74 74),Z2770,Z2770⟩⟩,⟨⟨(R Z586 u10 10),Z4344,(R Z7849 u119 119),(R Z586 u10 10)⟩,⟨(R u96 Z1458 96),Z5503,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6282,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3031,Z7054,Z3031,Z3031⟩⟩,⟨⟨Z749,Z4875,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5725,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6544,Z2329,Z2329⟩,⟨Z3235,(R (R (R Z7211 u10 10) u74 74) u119 119),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3521,Z7397,(R u1 Z201 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5138,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1905,(R (R Z5964 u10 10) u74 74),Z1905,Z1905⟩,⟨(R u113 Z2509 113),Z6769,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3828,Z7736,Z341⟩,⟨(R Z1333 u10 10),Z5280,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2028 u119 119),Z6142,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z2792 51),Z6944,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z628,Z4648,Z628,Z628⟩,⟨Z1519,Z5554,Z1519,Z1519⟩,⟨Z2230,Z6324,Z2230,Z2230⟩,⟨(R u116 Z3093 116),Z7100,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4916,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5752,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7255 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R (R (R Z7261 u10 10) u74 74) u119 119),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4955,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨(R u48 Z2352 48),Z6602,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3531,(R Z7419 u119 119),(R u1 Z212 1)⟩,⟨(R u21 Z1100 21),Z5143,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1918,Z5978,Z1918,Z1918⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6777,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3842,Z7746,(R Z349 u67 67)⟩,⟨(R u89 Z1342 89),Z5288,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2039 48),Z6160,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z2804 51),Z6952,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R Z639 u9 9),Z4720,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5561,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2236,Z6342,Z2236,Z2236⟩,⟨Z3115,Z7129,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R (R (R Z7287 u10 10) u74 74) u119 119),(R u65 Z65 65)⟩,⟨(R Z930 u81 81),Z5053,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1760,Z5814,Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z6652,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z267,Z3635,Z7496,Z267⟩,⟨Z1147,Z5183,Z1147,Z1147⟩,⟨Z1948,Z6020,Z1948,Z1948⟩,⟨(R u116 Z2671 116),Z6848,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z386,Z3872,Z7775,Z386⟩,⟨(R u89 Z1399 89),Z5422,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2083,(R (R Z6202 u10 10) u74 74),Z2083,Z2083⟩,⟨Z2959,Z7004,Z2959,Z2959⟩⟩,⟨⟨(R Z669 u73 73),Z4773,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z6392,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u121 121),(R Z7154 u119 119),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z146,Z3439,Z7327,Z146⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5070,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1831,Z5848,Z1831,Z1831⟩,⟨(R u112 Z2437 112),Z6717,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3672,Z7590,Z292⟩,⟨(R u32 Z1206 32),Z5221,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,Z6064,Z1970,Z1970⟩,⟨Z2749,Z6891,Z2749,Z2749⟩⟩,⟨⟨Z544,Z4100,(R Z7808 u119 119),Z544⟩,⟨(R u32 Z1431 32),Z5477,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6244,Z2164,Z2164⟩,⟨(R Z2995 u121 121),Z7036,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4839,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2308,(R Z6435 u119 119),Z2308,Z2308⟩,⟨Z3201,(R (R Z7189 u10 10) u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z186,Z3488,Z7372,Z186⟩,⟨(R u116 Z1025 116),Z5107,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),Z5875,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2477 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z319,Z3761,Z7613,Z319⟩,⟨(R u96 Z1245 96),Z5260,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,(R (R Z6104 u10 10) u74 74),Z2004,Z2004⟩,⟨Z2776,(R (R Z6916 u10 10) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z600,Z4512,Z600,Z600⟩,⟨(R u21 Z1480 21),Z5508,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2204,Z6292,Z2204,Z2204⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7064 u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z765,Z4893,Z765,Z765⟩,⟨(R u96 Z1647 96),Z5733,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2334,Z6564,Z2334,Z2334⟩,⟨Z3260,(R (R Z7220 u10 10) u74 74),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R (R Z7265 u10 10) u74 74),(R u65 Z23 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4981,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5797,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z6616 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R Z7457 u119 119),(R u65 Z227 65)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,⟨(R u113 Z2555 113),Z6804,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3858,(R Z7759 u119 119),Z354⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6168,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨Z647,Z4741,Z647,Z647⟩,⟨(R u32 Z1535 32),Z5565,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨Z3133,Z7136,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3393,(R (R Z7292 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R Z934 u81 81),Z5058,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,Z5825,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6686,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z276,Z3644,Z7523,Z276⟩,⟨(R u21 Z1164 21),Z5187,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6853,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z403,Z3876,Z7780,Z403⟩,⟨Z1403,Z5430,Z1403,Z1403⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6218 u10 10) u74 74) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7008,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4789,Z680,Z680⟩,⟨(R u32 Z1577 32),Z5624,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),Z6410,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3175,(R Z7167 u119 119),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z159,Z3447,Z7353,Z159⟩,⟨Z1001,Z5078,Z1001,Z1001⟩,⟨Z1845,Z5856,Z1845,Z1845⟩,⟨(R u48 Z2461 48),(R (R Z6731 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z296,Z3697,Z7596,Z296⟩,⟨(R u32 Z1216 32),Z5230,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,Z6072,Z1974,Z1974⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6897 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4172,(R Z7814 u119 119),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5481,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6262,Z2170,Z2170⟩,⟨Z2999,(R (R Z7045 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z737,Z4859,Z737,Z737⟩,⟨(R u32 Z1627 32),Z5706,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2312,Z6446,Z2312,Z2312⟩,⟨Z3208,(R (R Z7200 u10 10) u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3505,Z7381,(R Z190 u67 67)⟩,⟨(R u116 Z1030 116),Z5118,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1873,Z5943,Z1873,Z1873⟩,⟨(R u112 Z2481 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z326,Z3810,(R Z7623 u119 119),Z326⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5264,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2016,Z6114,Z2016,Z2016⟩,⟨Z2780,Z6925,Z2780,Z2780⟩⟩,⟨⟨(R Z617 u74 74),Z4592,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1499 89),Z5531,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2217,Z6310,Z2217,Z2217⟩,⟨Z3075,Z7082,Z3075,Z3075⟩⟩,⟨⟨Z772,Z4902,Z772,Z772⟩,⟨(R u96 Z1651 96),Z5743,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,Z6572,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7225 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3335,(R (R Z7270 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z920,Z5014,Z920,Z920⟩,⟨Z1750,Z5804,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z6628,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z244 u85 85),Z3615,Z7481,(R Z244 u85 85)⟩,⟨Z1137,Z5158,Z1137,Z1137⟩,⟨Z1930,Z6004,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6816,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z366,Z3862,(R Z7764 u119 119),Z366⟩,⟨Z1385,Z5307,Z1385,Z1385⟩,⟨(R u112 Z2064 112),(R (R Z6178 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u52 52),Z6992,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z654,Z4754,Z654,Z654⟩,⟨(R u96 Z1549 96),Z5580,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6368,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3145,(R Z7141 u119 119),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,Z7310,(R u1 Z92 1)⟩,⟨(R u51 Z943 51),Z5062,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1787 u33 33),Z5831,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2429 112),(R Z6696 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3658,Z7544,Z284⟩,⟨Z1191,Z5197,Z1191,Z1191⟩,⟨Z1958,Z6040,Z1958,Z1958⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6865 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z517,Z3880,(R Z7791 u119 119),Z517⟩,⟨Z1411,Z5453,Z1411,Z1411⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6224 u10 10) u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2985,(R Z7018 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z695,Z4807,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5658,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z6418,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R (R Z7178 u10 10) u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z178,Z3454,Z7360,Z178⟩,⟨(R Z1015 u52 52),Z5094,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1850 116),Z5862,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2467 48),Z6738,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z300,Z3706,(R Z7601 u119 119),Z300⟩,⟨(R u96 Z1229 96),Z5236,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,Z6084,Z1981,Z1981⟩,⟨Z2764,(R (R Z6903 u10 10) u74 74),Z2764,Z2764⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4236,(R Z7829 u119 119),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5499,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6274,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3009,(R (R Z7050 u10 10) u74 74),Z3009,Z3009⟩⟩,⟨⟨Z741,Z4867,Z741,Z741⟩,⟨(R u32 Z1633 32),Z5721,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2326,Z6538,Z2326,Z2326⟩,⟨Z3226,(R (R Z7206 u10 10) u74 74),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3514,(R Z7393 u119 119),(R u1 Z195 1)⟩,⟨(R u21 Z1044 21),Z5128,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z5956,Z1899,Z1899⟩,⟨(R u112 Z2485 112),(R (R Z6763 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z335,Z3823,Z7632,Z335⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5271,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨Z2784,Z6936,Z2784,Z2784⟩⟩,⟨⟨Z622,Z4628,Z622,Z622⟩,⟨Z1508,Z5540,Z1508,Z1508⟩,⟨Z2226,Z6318,Z2226,Z2226⟩,⟨(R u116 Z3086 116),Z7097,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z777,Z4910,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5748,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,Z6584,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7250 u10 10) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3352,(R (R Z7276 u10 10) u74 74),(R u1 Z42 1)⟩,⟨Z924,Z5020,Z924,Z924⟩,⟨Z1756,Z5810,Z1756,Z1756⟩,⟨(R u112 Z2387 112),(R Z6640 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z256,Z3619,Z7491,Z256⟩,⟨Z1141,Z5164,Z1141,Z1141⟩,⟨Z1937,(R Z6014 u119 119),Z1937,Z1937⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6843,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z380,Z3868,Z7769,Z380⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨(R u112 Z2071 112),(R (R Z6194 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2885 116),(R Z6997 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z664,Z4762,Z664,Z664⟩,⟨(R u96 Z1559 96),Z5584,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6382,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u121 121),Z7147,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3433,Z7322,(R u1 Z102 1)⟩,⟨Z967,Z5066,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u115 115),Z5836,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6708,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z288,Z3665,(R Z7562 u119 119),Z288⟩,⟨(R (R Z1198 u85 85) u119 119),Z5211,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u113 Z2724 113),(R Z6879 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z530,Z4020,Z7796,Z530⟩,⟨(R u32 Z1424 32),Z5462,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,(R (R Z6230 u10 10) u74 74),Z2144,Z2144⟩,⟨Z2991,Z7029,Z2991,Z2991⟩⟩,⟨⟨Z707,Z4821,Z707,Z707⟩,⟨(R u96 Z1602 96),Z5679,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2302,Z6430,Z2302,Z2302⟩,⟨Z3190,(R (R Z7183 u10 10) u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z182,Z3460,(R Z7366 u119 119),Z182⟩,⟨(R u116 Z1019 116),Z5101,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1856 116),Z5869,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2473 112),Z6743,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3756,Z7605,Z308⟩,⟨(R u96 Z1238 96),Z5253,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1992,Z6096,Z1992,Z1992⟩,⟨Z2771,(R (R Z6909 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R Z588 u10 10),Z4392,(R Z7850 u119 119),(R Z588 u10 10)⟩,⟨Z1466,Z5504,Z1466,Z1466⟩,⟨(R Z2188 u74 74),Z6284,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3032,Z7055,Z3032,Z3032⟩⟩,⟨⟨Z761,Z4878,Z761,Z761⟩,⟨(R u96 Z1643 96),Z5727,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z6552,Z2330,Z2330⟩,⟨Z3236,(R (R Z7213 u10 10) u74 74),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3522,(R Z7407 u119 119),(R u1 Z205 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5139,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1906,Z5966,Z1906,Z1906⟩,⟨(R u113 Z2516 113),Z6770,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z342,Z3829,(R Z7737 u119 119),Z342⟩,⟨(R u89 Z1335 89),Z5281,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2029 u119 119),Z6150,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u51 Z2794 51),Z6946,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z632,Z4652,Z632,Z632⟩,⟨(R u32 Z1520 32),Z5555,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z6332,Z2231,Z2231⟩,⟨Z3101,Z7102,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4920,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5760,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,Z6594,Z2348,Z2348⟩,⟨Z3317,(R (R Z7256 u10 10) u74 74),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R (R Z7262 u10 10) u74 74),(R u1 Z8 1)⟩,⟨Z883,Z4957,Z883,Z883⟩,⟨Z1723,Z5793,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z6604,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3533,Z7421,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1101 21),Z5144,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1919,Z5980,Z1919,Z1919⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6793,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3848,Z7749,(R Z351 u67 67)⟩,⟨Z1348,Z5291,Z1348,Z1348⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2805 51),(R Z6955 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z640 u9 9),Z4732,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5562,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2237,Z6344,Z2237,Z2237⟩,⟨Z3121,Z7130,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R (R (R Z7288 u10 10) u74 74) u119 119),(R u65 Z67 65)⟩,⟨(R Z931 u81 81),Z5054,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1761,Z5815,Z1761,Z1761⟩,⟨(R u48 Z2404 48),(R Z6676 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z268,Z3637,(R Z7497 u119 119),Z268⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z1950,Z6022,Z1950,Z1950⟩,⟨(R u116 Z2672 116),Z6849,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z389,Z3873,Z7777,Z389⟩,⟨(R u89 Z1400 89),Z5423,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2084,(R (R Z6206 u10 10) u74 74),Z2084,Z2084⟩,⟨Z2962,(R Z7005 u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z670 u73 73),Z4774,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1574 32),Z5618,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),Z6396,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7156,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z151,Z3443,(R Z7328 u119 119),Z151⟩,⟨Z989,Z5071,Z989,Z989⟩,⟨Z1833,Z5849,Z1833,Z1833⟩,⟨(R u48 Z2456 48),Z6721,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z293,Z3675,Z7592,Z293⟩,⟨(R u32 Z1209 32),Z5224,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z6066,Z1971,Z1971⟩,⟨Z2750,Z6892,Z2750,Z2750⟩⟩,⟨⟨Z545,Z4124,Z7810,Z545⟩,⟨(R u32 Z1432 32),Z5478,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6254,Z2165,Z2165⟩,⟨(R Z2996 u121 121),(R (R Z7040 u10 10) u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z724,Z4848,Z724,Z724⟩,⟨(R u96 Z1607 96),Z5701,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2309,(R Z6436 u119 119),Z2309,Z2309⟩,⟨Z3203,(R (R Z7193 u10 10) u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z187,Z3491,(R Z7373 u119 119),Z187⟩,⟨Z1027,Z5110,Z1027,Z1027⟩,⟨(R u116 Z1864 116),Z5879,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z320,Z3762,(R Z7614 u119 119),Z320⟩,⟨(R u96 Z1247 96),Z5261,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z6108,Z2007,Z2007⟩,⟨Z2777,Z6918,Z2777,Z2777⟩⟩,⟨⟨(R Z612 u74 74),Z4528,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u21 Z1481 21),Z5516,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2205,Z6296,Z2205,Z2205⟩,⟨(R (R Z3049 u115 115) u121 121),Z7066,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z767,Z4898,Z767,Z767⟩,⟨(R u96 Z1648 96),Z5738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,Z6566,Z2335,Z2335⟩,⟨(R Z3261 u119 119),(R (R Z7222 u10 10) u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,(R (R Z7267 u10 10) u74 74),(R u65 Z30 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z5001,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5799,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6620,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3572,Z7459,(R u65 Z231 65)⟩,⟨Z1121,Z5148,Z1121,Z1121⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z6808,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3859,Z7761,Z356⟩,⟨Z1380,Z5304,Z1380,Z1380⟩,⟨(R u48 Z2050 48),(R (R Z6170 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2843,Z6966,Z2843,Z2843⟩⟩,⟨⟨Z648,Z4742,Z648,Z648⟩,⟨(R u96 Z1546 96),Z5577,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨Z3139,Z7137,Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3394,(R Z7303 u119 119),(R u1 Z89 1)⟩,⟨Z936,Z5059,Z936,Z936⟩,⟨(R u51 Z1773 51),Z5827,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2410 48),Z6688,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z277,Z3651,Z7529,Z277⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6854,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z404,Z3877,(R Z7787 u119 119),Z404⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨Z2110,(R (R (R Z6219 u10 10) u74 74) u119 119),Z2110,Z2110⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7012 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4799,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1578 32),Z5634,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6412,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3176,(R Z7168 u119 119),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z161,Z3449,Z7354,Z161⟩,⟨Z1010,Z5083,Z1010,Z1010⟩,⟨Z1846,Z5857,Z1846,Z1846⟩,⟨(R u48 Z2462 48),Z6732,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z297,Z3701,Z7597,Z297⟩,⟨(R u32 Z1218 32),Z5231,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨(R (R Z2757 u50 50) u53 53),Z6898,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4212,(R Z7823 u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5484,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6264,Z2176,Z2176⟩,⟨(R u51 Z3004 51),(R (R Z7046 u10 10) u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z738,Z4861,Z738,Z738⟩,⟨(R u32 Z1628 32),Z5707,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,Z6448,Z2313,Z2313⟩,⟨Z3210,(R (R Z7201 u10 10) u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3508,(R Z7388 u119 119),(R Z191 u67 67)⟩,⟨(R u116 Z1031 116),Z5122,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5946,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),(R (R Z6759 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z3813,(R Z7628 u119 119),Z329⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5265,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨Z2781,Z6927,Z2781,Z2781⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1502,Z5534,Z1502,Z1502⟩,⟨Z2219,Z6312,Z2219,Z2219⟩,⟨(R Z3077 u52 52),Z7085,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z773,Z4903,Z773,Z773⟩,⟨(R u96 Z1652 96),Z5744,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,Z6574,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7226 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3337,(R (R Z7271 u10 10) u74 74),(R u1 Z38 1)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨Z1751,Z5805,Z1751,Z1751⟩,⟨(R u112 Z2378 112),Z6634,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z247,Z3616,(R Z7483 u119 119),Z247⟩,⟨Z1138,Z5160,Z1138,Z1138⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6839,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z377,Z3863,(R Z7765 u119 119),Z377⟩,⟨(R u89 Z1388 89),Z5308,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2065 112),(R (R Z6180 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z2878 116),Z6993,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z658,Z4757,Z658,Z658⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6370,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3146,Z7142,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,Z7315,(R u1 Z99 1)⟩,⟨(R u51 Z946 51),Z5063,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1796,Z5832,Z1796,Z1796⟩,⟨(R u112 Z2430 112),(R Z6698 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3660,Z7547,Z285⟩,⟨(R Z1195 u85 85),Z5198,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u116 Z2680 116),Z6867,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z518,Z3881,(R Z7792 u119 119),Z518⟩,⟨(R u32 Z1418 32),Z5455,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,(R (R Z6226 u10 10) u74 74),Z2136,Z2136⟩,⟨Z2988,Z7020,Z2988,Z2988⟩⟩,⟨⟨(R Z697 u10 10),Z4812,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z6420,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,(R (R Z7179 u10 10) u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z179,Z3455,Z7362,Z179⟩,⟨Z1016,Z5097,Z1016,Z1016⟩,⟨(R u116 Z1852 116),Z5864,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2468 48),Z6739,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z302,Z3708,Z7602,Z302⟩,⟨(R u96 Z1232 96),Z5242,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,(R Z6086 u119 119),Z1989,Z1989⟩,⟨Z2768,(R (R Z6904 u10 10) u74 74),Z2768,Z2768⟩⟩,⟨⟨Z573,Z4284,(R Z7843 u119 119),Z573⟩,⟨(R u96 Z1456 96),Z5501,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6276,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u51 Z3016 51),(R (R Z7051 u10 10) u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z747,Z4868,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5723,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,Z6540,Z2327,Z2327⟩,⟨Z3228,(R (R Z7207 u10 10) u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3515,(R Z7394 u119 119),(R u1 Z199 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5133,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1900,Z5958,Z1900,Z1900⟩,⟨(R u112 Z2487 112),Z6765,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z336,Z3826,Z7733,Z336⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨(R Z2026 u119 119),Z6136,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2785,Z6937,Z2785,Z2785⟩⟩,⟨⟨Z626,Z4632,Z626,Z626⟩,⟨(R u89 Z1511 89),Z5541,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2228,Z6320,Z2228,Z2228⟩,⟨(R u116 Z3087 116),Z7098,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4911,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5749,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,(R Z6586 u119 119),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7252 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3372,(R (R (R Z7283 u10 10) u74 74) u119 119),(R u1 Z45 1)⟩,⟨Z926,Z5027,Z926,Z926⟩,⟨Z1757,Z5811,Z1757,Z1757⟩,⟨(R u112 Z2389 112),Z6644,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z261,Z3620,Z7492,Z261⟩,⟨(R Z1142 u85 85),Z5167,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1943,(R Z6015 u119 119),Z1943,Z1943⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6844 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z382,Z3869,Z7771,Z382⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R u112 Z2073 112),(R (R Z6196 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2890 u119 119),Z6999,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z665 u73 73),Z4763,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5585,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6384,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u121 121),(R Z7148 u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,Z7323,(R u1 Z103 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5067,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5837,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z6710,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z289,Z3666,(R Z7563 u119 119),Z289⟩,⟨(R Z1199 u119 119),Z5213,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6880 u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4032,Z7798,(R Z534 u9 9)⟩,⟨(R u32 Z1425 32),Z5463,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),(R (R Z6232 u10 10) u74 74),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2992,(R Z7031 u119 119),Z2992,Z2992⟩⟩,⟨⟨(R Z718 u74 74),Z4822,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1603 96),Z5681,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,Z6432,Z2303,Z2303⟩,⟨Z3191,(R (R (R Z7184 u10 10) u74 74) u119 119),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z183,Z3462,Z7367,Z183⟩,⟨Z1021,Z5104,Z1021,Z1021⟩,⟨Z1857,Z5870,Z1857,Z1857⟩,⟨(R u112 Z2474 112),(R Z6744 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3758,(R Z7608 u119 119),Z309⟩,⟨(R u96 Z1241 96),Z5257,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1993,Z6098,Z1993,Z1993⟩,⟨Z2773,(R (R Z6912 u10 10) u74 74),Z2773,Z2773⟩⟩,⟨⟨Z590,Z4396,(R Z7851 u119 119),Z590⟩,⟨(R u21 Z1474 21),Z5505,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z3035,Z7058,Z3035,Z3035⟩⟩,⟨⟨Z762,Z4879,Z762,Z762⟩,⟨(R u96 Z1644 96),Z5728,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,(R Z6554 u119 119),Z2331,Z2331⟩,⟨Z3250,(R (R Z7217 u10 10) u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3524,Z7409,(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5140,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1907,Z5970,Z1907,Z1907⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z6771,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z346,Z3830,Z7738,Z346⟩,⟨(R u89 Z1337 89),Z5283,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2032 48),Z6152,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2795,Z6949,Z2795,Z2795⟩⟩,⟨⟨Z633,Z4656,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5557,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,(R Z6334 u119 119),Z2232,Z2232⟩,⟨Z3105,(R Z7103 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4926,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5766,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),Z6595,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R (R Z7257 u10 10) u74 74),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3325,(R (R Z7263 u10 10) u74 74),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z894,Z4971,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5794,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6612,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z7422,(R u65 Z221 65)⟩,⟨(R u21 Z1102 21),Z5145,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1920,Z5990,Z1920,Z1920⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3849,(R Z7750 u119 119),(R Z352 u67 67)⟩,⟨Z1351,Z5293,Z1351,Z1351⟩,⟨(R u48 Z2045 48),Z6164,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2806 51),Z6957,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R Z643 u9 9),Z4733,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5563,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2238,Z6348,Z2238,Z2238⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7133 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,(R (R (R Z7289 u10 10) u74 74) u119 119),(R u65 Z68 65)⟩,⟨(R Z932 u81 81),Z5056,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1762,Z5816,Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z6680,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z270,Z3639,Z7499,Z270⟩,⟨(R u21 Z1160 21),Z5185,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,Z6024,Z1951,Z1951⟩,⟨(R u116 Z2673 116),Z6851,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z391,Z3874,(R Z7778 u119 119),Z391⟩,⟨(R u89 Z1401 89),Z5427,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6208 u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7006,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4775,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5621,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),Z6398,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,(R Z7163 u119 119),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z152,Z3445,Z7330,Z152⟩,⟨Z991,Z5072,Z991,Z991⟩,⟨(R Z1843 u52 52),Z5852,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2457 48),(R Z6727 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z294,Z3677,(R Z7593 u119 119),Z294⟩,⟨(R u32 Z1210 32),Z5225,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z6068,Z1972,Z1972⟩,⟨Z2754,Z6893,Z2754,Z2754⟩⟩,⟨⟨Z548,Z4148,(R Z7812 u119 119),Z548⟩,⟨(R u96 Z1440 96),Z5479,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z6256,Z2167,Z2167⟩,⟨(R Z2997 u121 121),(R (R Z7043 u10 10) u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z735,Z4849,Z735,Z735⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3206,(R (R Z7194 u10 10) u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3495,Z7375,(R Z188 u67 67)⟩,⟨(R u116 Z1028 116),Z5114,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1866,(R (R Z5887 u10 10) u74 74),Z1866,Z1866⟩,⟨(R u112 Z2479 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z322,Z3763,Z7616,Z322⟩,⟨Z1250,Z5262,Z1250,Z1250⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨Z2778,Z6922,Z2778,Z2778⟩⟩,⟨⟨(R Z614 u74 74),Z4536,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u21 Z1486 21),Z5520,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2208,Z6298,Z2208,Z2208⟩,⟨(R (R Z3051 u115 115) u121 121),Z7072,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z769,Z4900,Z769,Z769⟩,⟨(R u96 Z1649 96),Z5741,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,Z6568,Z2336,Z2336⟩,⟨(R Z3262 u119 119),(R (R (R Z7223 u10 10) u74 74) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3331,(R (R (R Z7268 u10 10) u74 74) u119 119),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z907 u17 17) u50 50),Z5002,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5800,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6622,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,Z7460,(R u65 Z233 65)⟩,⟨Z1133,Z5152,Z1133,Z1133⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,Z3860,Z7762,Z359⟩,⟨(R Z1381 u25 25),Z5305,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2058 112),(R (R Z6174 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,(R Z6967 u119 119),Z2864,Z2864⟩⟩,⟨⟨Z652,Z4750,Z652,Z652⟩,⟨(R u96 Z1547 96),Z5578,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,Z6364,Z2242,Z2242⟩,⟨Z3140,Z7138,Z3140,Z3140⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,Z7305,(R u1 Z90 1)⟩,⟨Z941,Z5060,Z941,Z941⟩,⟨(R u51 Z1775 51),Z5828,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2411 48),(R Z6692 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z281,Z3654,Z7534,Z281⟩,⟨Z1173,Z5191,Z1173,Z1173⟩,⟨Z1956,(R (R Z6034 u10 10) u74 74),Z1956,Z1956⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6859 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z405,Z3878,Z7788,Z405⟩,⟨Z1405,Z5439,Z1405,Z1405⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R (R Z6220 u10 10) u74 74) u119 119),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2983,Z7014,Z2983,Z2983⟩⟩,⟨⟨(R Z693 u10 10),Z4804,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1580 32),Z5649,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z6414,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3179,(R Z7169 u119 119),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z164,Z3451,Z7357,Z164⟩,⟨(R Z1012 u52 52),Z5091,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u116 Z1847 116),Z5858,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2465 48),Z6734,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z298,Z3703,Z7598,Z298⟩,⟨(R u32 Z1219 32),Z5233,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,Z6076,Z1976,Z1976⟩,⟨(R (R Z2759 u50 50) u53 53),Z6899,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4224,Z7825,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5486,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6266,Z2179,Z2179⟩,⟨Z3005,(R (R Z7048 u10 10) u74 74),Z3005,Z3005⟩⟩,⟨⟨Z739,Z4862,Z739,Z739⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,Z6534,Z2314,Z2314⟩,⟨Z3222,(R (R Z7202 u10 10) u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3510,Z7390,(R Z192 u67 67)⟩,⟨(R u116 Z1034 116),Z5123,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5951,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z3816,(R Z7629 u119 119),Z330⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5266,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2021,Z6120,Z2021,Z2021⟩,⟨Z2782,(R Z6928 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z620,Z4620,Z620,Z620⟩,⟨(R u89 Z1504 89),Z5537,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2223,Z6314,Z2223,Z2223⟩,⟨(R Z3078 u52 52),Z7090,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z774,Z4904,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5745,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,Z6576,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7248 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3339,(R (R Z7273 u10 10) u74 74),(R u1 Z39 1)⟩,⟨Z922,Z5016,Z922,Z922⟩,⟨Z1753,Z5807,Z1753,Z1753⟩,⟨(R u112 Z2385 112),Z6636,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z249,Z3617,(R Z7484 u119 119),Z249⟩,⟨Z1139,Z5161,Z1139,Z1139⟩,⟨Z1932,Z6012,Z1932,Z1932⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6840,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z378,Z3864,Z7766,Z378⟩,⟨(R u89 Z1389 89),Z5309,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2067 112),(R (R Z6182 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2879 116),Z6994,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z659,Z4758,Z659,Z659⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6372,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z7143,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,(R Z7316 u119 119),(R u1 Z100 1)⟩,⟨(R u51 Z955 51),Z5064,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1812 u115 115),Z5833,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2431 112),(R Z6700 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z286,Z3661,(R Z7557 u119 119),Z286⟩,⟨(R (R Z1196 u85 85) u119 119),Z5203,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1960,Z6044,Z1960,Z1960⟩,⟨(R u113 Z2712 113),(R Z6874 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z519,Z3885,(R Z7793 u119 119),Z519⟩,⟨(R u32 Z1419 32),Z5459,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,(R (R Z6227 u10 10) u74 74),Z2138,Z2138⟩,⟨Z2989,(R Z7027 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z705,Z4816,Z705,Z705⟩,⟨(R u96 Z1600 96),Z5676,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3184,(R (R Z7180 u10 10) u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z180,Z3456,Z7363,Z180⟩,⟨Z1017,Z5098,Z1017,Z1017⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨(R u48 Z2471 48),Z6740,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z303,Z3710,Z7603,Z303⟩,⟨(R u96 Z1235 96),Z5247,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,(R Z6088 u119 119),Z1990,Z1990⟩,⟨Z2769,(R (R Z6907 u10 10) u74 74),Z2769,Z2769⟩⟩,⟨⟨Z574,Z4288,(R Z7844 u119 119),Z574⟩,⟨(R u96 Z1457 96),Z5502,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),(R Z6280 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3018,(R (R Z7052 u10 10) u74 74),Z3018,Z3018⟩⟩,⟨⟨Z748,Z4870,Z748,Z748⟩,⟨(R u32 Z1638 32),Z5724,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2328,Z6542,Z2328,Z2328⟩,⟨Z3234,(R (R Z7210 u10 10) u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3517,Z7395,(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5137,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1901,(R (R Z5962 u10 10) u74 74),Z1901,Z1901⟩,⟨(R u113 Z2507 113),Z6766,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3827,Z7734,Z340⟩,⟨(R (R Z1330 u10 10) u25 25),Z5277,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2027 u119 119),Z6138,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2786,(R Z6942 u119 119),Z2786,Z2786⟩⟩,⟨⟨Z627,Z4640,Z627,Z627⟩,⟨(R Z1516 u85 85),Z5551,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2229,Z6322,Z2229,Z2229⟩,⟨(R u116 Z3092 116),Z7099,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4912,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5751,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,(R Z6588 u119 119),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7253 u10 10) u74 74) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3375,(R (R Z7284 u10 10) u74 74),(R u65 Z62 65)⟩,⟨Z927,Z5028,Z927,Z927⟩,⟨Z1758,Z5812,Z1758,Z1758⟩,⟨Z2399,Z6646,Z2399,Z2399⟩⟩,⟨⟨Z262,Z3632,Z7493,Z262⟩,⟨(R Z1143 u85 85),Z5173,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1945,(R Z6016 u119 119),Z1945,Z1945⟩,⟨(R u116 Z2668 116),Z6846,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z383,Z3870,(R Z7772 u119 119),Z383⟩,⟨(R u89 Z1397 89),Z5414,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2074 112),(R (R Z6198 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7000,Z2946,Z2946⟩⟩,⟨⟨(R Z666 u73 73),Z4767,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5586,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R Z6386 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3154 u121 121),Z7150,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3436,Z7324,(R u1 Z104 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5068,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6712,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z290,Z3668,Z7588,Z290⟩,⟨(R (R Z1200 u85 85) u119 119),Z5217,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨Z2734,Z6883,Z2734,Z2734⟩⟩,⟨⟨(R Z536 u9 9),Z4092,(R Z7799 u119 119),(R Z536 u9 9)⟩,⟨(R u32 Z1426 32),Z5473,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),Z6236,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2993 u121 121),(R Z7033 u119 119),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4825,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1604 96),Z5684,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,(R Z6433 u119 119),Z2305,Z2305⟩,⟨Z3192,(R (R Z7185 u10 10) u74 74),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z184,Z3463,Z7368,Z184⟩,⟨(R u116 Z1022 116),Z5105,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1858 116),Z5871,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2475 112),Z6747,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3759,Z7610,Z310⟩,⟨(R u96 Z1242 96),Z5258,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1996,Z6100,Z1996,Z1996⟩,⟨Z2774,(R (R (R Z6913 u10 10) u74 74) u119 119),Z2774,Z2774⟩⟩,⟨⟨(R Z591 u10 10),Z4484,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u21 Z1475 21),Z5506,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2193,Z6288,Z2193,Z2193⟩,⟨Z3044,Z7059,Z3044,Z3044⟩⟩,⟨⟨Z763,Z4882,Z763,Z763⟩,⟨(R u96 Z1645 96),Z5730,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,(R Z6556 u119 119),Z2332,Z2332⟩,⟨Z3253,(R (R Z7218 u10 10) u74 74),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3525,Z7415,(R u1 Z207 1)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z1911,Z5974,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6774,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3831,Z7743,(R Z347 u67 67)⟩,⟨(R u89 Z1338 89),Z5284,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2035 48),(R Z6154 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,Z6950,Z2796,Z2796⟩⟩,⟨⟨Z634,Z4664,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5558,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2234,(R Z6336 u119 119),Z2234,Z2234⟩,⟨Z3108,Z7105,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4927,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),Z6596,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R (R Z7258 u10 10) u74 74),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37429 ok37429)
