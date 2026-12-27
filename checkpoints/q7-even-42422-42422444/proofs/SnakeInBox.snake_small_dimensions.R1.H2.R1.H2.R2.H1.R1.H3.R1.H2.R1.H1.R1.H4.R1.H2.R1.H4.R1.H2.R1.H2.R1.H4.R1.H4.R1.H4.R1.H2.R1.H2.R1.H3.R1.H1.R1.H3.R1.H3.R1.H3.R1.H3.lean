import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s34309 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855121781696298680336) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 9372080992216517935150) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1157560355305472038) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 9076743918260092289038) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 41783321034765) (lf 7895918115857467949080) (lf 41783321034765) (lf 41783321034765)) (node (lf 97318524477583) (lf 9372062992111659581512) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1157560360137310318) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 7748380198661611896868) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 7527109338470707314718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 88519813005320) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415303) (lf 8560199052099731406856) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105585) (lf 8560235097389424853030) (lf 2105585) (lf 2105585))) (node (node (lf 12819095695) (lf 9371765739143089799212) (lf 12819095695) (lf 12819095695)) (node (lf 516129) (lf 909815644944941070) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 8781596011980690964492) (lf 17114587295) (lf 17114587295)) (node (lf 3441009) (lf 9076870049835984470086) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13355835527) (lf 9297870661063897497616) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 9371900852629469298742) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1071950180607967274) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856700463) (lf 91264028819476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112711552966797) (lf 8855355973274968883224) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 9298239989218691383372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 7748272096877392019464) (lf 7583965261) (lf 7583965261)) (node (lf 1117028512710705334) (lf 1044925280483311652) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14429905049) (lf 9150368779262130241576) (lf 14429905049) (lf 14429905049)) (node (lf 12416622761) (lf 1157552656710696968) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 747674506507747340) (lf 14564384969) (lf 14564384969)) (node (lf 3473689) (lf 7748524317148222898218) (lf 3473689) (lf 3473689))) (node (node (lf 95119098552453) (lf 8043744281021662281772) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 141298653020180) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 1107963581577723918) (lf 1810593) (lf 1810593)) (lf 878288798419763216))) (node (node (node (lf 110512261111943) (lf 7896107262643771342864) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 8043744288718243676218) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 141303619682372) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 108856349327380) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 8855148809891132719132) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879653521) (lf 9372081009808703979598) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 6125057697579801018376) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523849787) (lf 8781596025174830497828) (lf 8523849787) (lf 8523849787))) (node (node (lf 972878685320454280) (lf 8855337967672552390696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 76970377617420) (lf 4094009373) (lf 4094009373)) (node (lf 14967070931) (lf 8781388846397831544844) (lf 14967070931) (lf 14967070931)) (node (lf 3391789) (lf 9076843012845057409066) (lf 3391789) (lf 3391789))) (node (node (lf 29689901285415) (lf 7896026214343152943150) (lf 29689901285415) (lf 29689901285415)) (node (lf 5235081287) (lf 765702099425329185) (lf 5235081287) (lf 5235081287)) (node (lf 16443547813) (lf 8781397854696597929998) (lf 16443547813) (lf 16443547813)) (lf 927848736225869854))) (node (node (node (lf 7379454317793767399556) (lf 7379400274593406222360) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580123812) (lf 7896134315027861192776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535523106831) (lf 1157552661139882058) (lf 44535523106831) (lf 44535523106831)) (node (lf 68177774944340) (lf 1098989367538040852) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 44531361898509) (lf 9372026939125384740892) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058213) (lf 9298276025712291807322) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632852) (lf 9076545756577952743432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800671) (lf 945847186716393510) (lf 8523800671) (lf 8523800671))) (node (node (lf 1286173) (lf 9298140890235679752232) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 1157560353560641548) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 8781415867995595816972) (lf 14832738461) (lf 14832738461)) (node (lf 3539273) (lf 1108000964973576260) (lf 3539273) (lf 3539273))) (node (node (lf 1035927981531652230) (lf 8855364992568851546158) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 765703206922960934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 1098956382189158414) (lf 62129453998121) (lf 62129453998121)) (lf 954876383787122766)))) (node (node (node (node (lf 1597579) (lf 6420169578360718196752) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 9371864822732938641460) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 891806189405683745) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130857655943338) (lf 9076897040647423164430) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 95117487743115) (lf 9371657641756916432920) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 9150512914241415659596) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 6272523563778688778248) (lf 131406606491791) (lf 131406606491791)) (node (lf 69277286588502) (lf 9076545771971115532324) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 18388500500) (lf 9298077834343338311710) (lf 18388500500) (lf 18388500500)) (node (lf 12819292327) (lf 747672313591545864) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164807) (lf 9076743914961557405704) (lf 135804116164807) (lf 135804116164807)) (node (lf 3514795) (lf 8781695105466144456742) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 7896107278036934131756) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 1157540562485264398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 9076842996352382992396) (lf 729169) (lf 729169)) (node (lf 3539313) (lf 8781695125257353756746) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 7895981161854204739600) (lf 1122313) (lf 1122313)) (node (lf 3892674603) (lf 9150666024534118629430) (lf 3892674603) (lf 3892674603)) (node (lf 120410282221707) (lf 1157560355573907498) (lf 120410282221707) (lf 120410282221707)) (node (lf 61580100878382) (lf 1044926379994693652) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7527046286980976582794) (lf 9372026936926361485336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 9372081008709192351820) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 9076437670186895654920) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 7453376408669798318116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905031) (lf 9150404808059149271080) (lf 14429905031) (lf 14429905031)) (node (lf 16711622825) (lf 1157560353292206088) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 909804095509004300) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 9076689890457726533674) (lf 3391773) (lf 3391773))) (node (node (lf 125905424130181) (lf 8855419034664868462636) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445588753034933305504) (lf 141300800765972) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 7305649321597894688782) (lf 2105553) (lf 2105553)) (lf 878288798956634136))) (node (node (node (lf 92919001325701) (lf 9298077826646756917264) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009387) (lf 9371909862027747311674) (lf 4094009387) (lf 4094009387)) (node (lf 6241755205) (lf 1157536168196784198) (lf 6241755205) (lf 6241755205)) (node (lf 111225898279995991730552880) (lf 130849266237460) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 6420223628153316507676) (lf 113811198713999) (lf 113811198713999)) (node (lf 12483739828) (lf 9298276022413756923988) (lf 12483739828) (lf 12483739828)) (node (lf 49483795300435) (lf 7748371176069194350600) (lf 49483795300435) (lf 49483795300435)) (node (lf 8456732730) (lf 9076843009546522525732) (lf 8456732730) (lf 8456732730))) (node (node (lf 12550643851) (lf 8855355982071061905448) (lf 12550643851) (lf 12550643851)) (node (lf 12685107357) (lf 891801246301208588) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 7305658327697637818380) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 945864778902454340) (lf 3424565) (lf 3424565))) (node (node (lf 100617059377319) (lf 8855337970971087274030) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 141298250580004) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 7305676343195658960910) (lf 15638257863) (lf 15638257863)) (lf 954870334929666092))) (node (node (node (lf 13624254603) (lf 8043483061248158040088) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 7896161336625625464904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104501263) (lf 1157559258209747018) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104933028021) (lf 1098993765584617492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072140) (lf 7822194193255813709854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 9372081028500401651824) (lf 134702859460773) (lf 134702859460773)) (node (lf 120960776315090) (lf 7748398197666958622728) (lf 120960776315090) (lf 120960776315090)) (node (lf 115457138711701987074490430) (lf 1107976775717650470) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12684861581) (lf 9298275998224501112872) (lf 12684861581) (lf 12684861581)) (node (lf 12819325103) (lf 738678859104550926) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 945832893065232396) (lf 6376054863) (lf 6376054863)) (node (lf 3539279) (lf 1108016358136594500) (lf 3539279) (lf 3539279))) (node (node (lf 22542605918217) (lf 9298113871936450363438) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 891803996489564198) (lf 48933166964805) (lf 48933166964805)) (node (lf 65977744687144) (lf 8560181040999756775438) (lf 65977744687144) (lf 65977744687144)) (lf 1135039060579942512)))) (node (node (node (node (lf 11074117765) (lf 6420178585559972954128) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 9372026952319524274228) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 909820594022334506) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 891802890870751252) (lf 8389238829) (lf 8389238829))) (node (node (lf 95117487743109) (lf 7527046284777389129752) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105872015) (lf 9298113888429124780108) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 8781280757807751200776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204444672215) (lf 7748398213060121411620) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004497941) (lf 9298239963929923944478) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 88519813398536) (lf 8120639541) (lf 8120639541)) (node (lf 16577716439) (lf 6272532573176966791180) (lf 16577716439) (lf 16577716439)) (node (lf 3440913) (lf 891806189405896746) (lf 3440913) (lf 3440913))) (node (node (lf 1319065) (lf 8855355984270085161004) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1098966829294845966) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 765690004797292558) (lf 1827037) (lf 1827037)) (node (lf 3473785) (lf 9003056058540317540434) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926082057) (lf 7527055287578597376016) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 9372080996614564446262) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456770) (lf 111061479538756) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407411798191) (lf 93463052107796) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 25840603766799) (lf 6420178592157042720796) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 9371909873022863589454) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 74771354255368) (lf 14027448465) (lf 14027448465)) (node (lf 136905775456473) (lf 9002902910864219226148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117659959230598) (lf 8855274917277769089064) (lf 117659959230598) (lf 117659959230598)) (node (lf 1548475) (lf 141296639574028) (lf 1548475) (lf 1548475)) (node (lf 16711884953) (lf 1098955282677137420) (lf 16711884953) (lf 16711884953)) (node (lf 3408159) (lf 9002920928561263624234) (lf 3408159) (lf 3408159))) (node (node (lf 125906229436549) (lf 9150666019036560490540) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 141302814277652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8781388847497343172622) (lf 1925349) (lf 1925349)) (lf 954870333587488792))) (node (node (node (lf 110511187435657) (lf 9298239956233342550032) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 9298239979323086733370) (lf 3020201997) (lf 3020201997)) (node (lf 120960239378634) (lf 1157552660871446598) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011731804336) (lf 945864778902454292) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6420178585566483398790) (lf 7600842270470639566876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 9150666042126304673878) (lf 1482805) (lf 1482805)) (node (lf 119860996235458) (lf 9076536749378697986056) (lf 119860996235458) (lf 119860996235458)) (node (lf 1024117) (lf 7305676356389798494246) (lf 1024117) (lf 1024117))) (node (node (lf 14698143883) (lf 8855364989270316662824) (lf 14698143883) (lf 14698143883)) (node (lf 16980091061) (lf 945832893064945676) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 8781397853597086302220) (lf 8389369885) (lf 8389369885)) (node (lf 3473729) (lf 1107994367903711300) (lf 3473729) (lf 3473729))) (node (node (lf 127005875314855) (lf 8043699246124900122670) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007083520135) (lf 945846087204503585) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 8781415869095107444750) (lf 16040911015) (lf 16040911015)) (lf 900827140340645946))) (node (node (node (lf 1400971) (lf 6198817661073102192664) (lf 1400971) (lf 1400971)) (node (lf 61026049810471) (lf 9150548940839411433544) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 1098993765584617505) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664330421) (lf 1108013059601661972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316511015053) (lf 9297933719155262193694) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170161703) (lf 141300800765985) (lf 65425170161703) (lf 65425170161703)) (node (lf 134155184308437) (lf 9076563770976462258184) (lf 134155184308437) (lf 134155184308437)) (node (lf 1153061708313116862) (lf 8781541983078813581350) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1288063580436160526) (lf 7600842279266732589100) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12819292319) (lf 765690004797399054) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1107962482066489356) (lf 14967070935) (lf 14967070935)) (node (lf 3375457) (lf 8560235114981610897478) (lf 3375457) (lf 3375457))) (node (node (lf 57728185999397) (lf 8855419035764380090414) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 945847186716147745) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899561) (lf 7748542316153569624078) (lf 136904835899561) (lf 136904835899561)) (lf 5829855753602429288464)))) (node (node (node (node (lf 11208302727) (lf 7822131135164449013776) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 9298059833138968330294) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5235114059) (lf 1157540564364312618) (lf 5235114059) (lf 5235114059)) (node (lf 8322121772) (lf 1071946878649925652) (lf 8322121772) (lf 8322121772))) (node (node (lf 112711552868493) (lf 8855211858086892765208) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 8855419052257054507084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 6272532570977943535624) (lf 5436465225) (lf 5436465225)) (node (lf 135805189939383) (lf 9076563786369625047076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282224793) (lf 7600842277067709333544) (lf 12282224793) (lf 12282224793)) (node (lf 12416639157) (lf 909815644542287880) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 8559928838321111941132) (lf 8120901717) (lf 8120901717)) (node (lf 3391763) (lf 1071950177185071146) (lf 3391763) (lf 3391763))) (node (node (lf 2953117733) (lf 8855364991469339918380) (lf 2953117733) (lf 2953117733)) (node (lf 1548449) (lf 91270269943828) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 945833992576466958) (lf 1826977) (lf 1826977)) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 9371729694952907980816) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944579064430763) (lf 9298077849736501100602) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058124478159274122) (lf 127554154201156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 1044928579017981972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42882966880271) (lf 7526983236581629083676) (lf 42882966880271) (lf 42882966880271)) (node (lf 16174686383) (lf 9298239990318203011150) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1044909887320129544) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302812229816) (lf 8781559996377811468324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028833030774792) (lf 7527172394363048755240) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1532075) (lf 1157516373094875148) (lf 1532075) (lf 1532075)) (node (lf 12765570287955625001034) (lf 738667309266403340) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424553) (lf 9002956957358282653738) (lf 3424553) (lf 3424553))) (node (node (lf 1026919682362613892) (lf 9372080991117006307372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5637767237) (lf 135250735710228) (lf 5637767237) (lf 5637767237)) (node (lf 1925315) (lf 747675608032788494) (lf 1925315) (lf 1925315)) (lf 878297595452440606))) (node (node (node (lf 7379382255801213173892) (lf 6198808653873847435288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 8855355999663247949896) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960038027404) (lf 1157560357452955718) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867093) (lf 1107994367903711252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842271574514024582) (lf 8855401011470265925660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950966136868) (lf 9372081014206750490710) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 46734814781461) (lf 7453232278088559411208) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609204125884) (lf 8781415882289246978086) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 119857371906186) (lf 9150548923247225389096) (lf 119857371906186) (lf 119857371906186)) (node (lf 4228341815) (lf 1071933684510367756) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 7305676342096147333132) (lf 14832853149) (lf 14832853149)) (node (lf 3375433) (lf 1107996566926999620) (lf 3375433) (lf 3375433))) (node (node (lf 819750800968704134) (lf 9371864819434403758126) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023044231) (lf 1157555957124677668) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 909805195021025294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1144024269602144328))) (node (node (node (lf 24740957921293) (lf 6862900447727854010392) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585039) (lf 9150566955237920948296) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 1099005860212703265) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135043461982617780) (lf 6272640672762163413028) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114910844559503) (lf 8043564129339985739806) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577405111) (lf 725156514947497992) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907527) (lf 7748524298456525225992) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056881) (lf 8560199068592405823526) (lf 1056881) (lf 1056881))) (node (node (lf 10551960982613844549646) (lf 9150368781461153497132) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 141296774184974) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 8781541968785162420236) (lf 14967038159) (lf 14967038159)) (node (lf 3490145) (lf 8781695123058330501190) (lf 3490145) (lf 3490145))) (node (node (lf 89464347826477860678565896) (lf 9298239972726016966702) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 1157552658723962918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 9076707889463073259534) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 1138821) (lf 9297843639466133225488) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 9371765743541136310324) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 93463052107809) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8781695092272004923406) (lf 16040943819) (lf 16040943819))) (node (node (lf 41784394776589) (lf 8855148807692109463576) (lf 41784394776589) (lf 41784394776589)) (node (lf 131403519221927) (lf 9372081006510169096264) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 1157560360539963508) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827109511223) (lf 8560036937906308562980) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 7822257243650597011486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499303) (lf 141296371138568) (lf 1499303) (lf 1499303)) (node (lf 14564384967) (lf 8560235080896750436360) (lf 14564384967) (lf 14564384967)) (node (lf 3416479) (lf 8781596026274342125606) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 909805198712061966) (lf 499761) (lf 499761)) (node (lf 778329) (lf 9002956940865608237068) (lf 778329) (lf 778329)) (node (lf 3457393) (lf 8560235117180634153034) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 6420241635954756255760) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 8855401025763917086774) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 1157555957527330858) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438094895) (lf 891803990382395412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6346382602072256233604) (lf 9298077831044803428376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 9372026965513663807564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 8559928836122088685576) (lf 5436448785) (lf 5436448785)) (node (lf 1144050110474928310) (lf 1071946878650187812) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12282224775) (lf 9371729708147047514152) (lf 12282224775) (lf 12282224775)) (node (lf 12416622745) (lf 1071945231127920648) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 765688905285664780) (lf 16711885015) (lf 16711885015)) (node (lf 3490073) (lf 8560181056392919564330) (lf 3490073) (lf 3490073))) (node (node (lf 125905692598437) (lf 8855401020266358947884) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 4563673108) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 6125057700878335901710) (lf 1777873) (lf 1777873)) (lf 900827137522073616))) (node (node (node (lf 84122371432581) (lf 7600977371862391160848) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703019) (lf 8855401027962940342330) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 141303753916484) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 111055641018388) (lf 7584211049) (lf 7584211049))) (node (node (lf 113809185431687) (lf 9150296715071022415900) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686377) (lf 9298140914424935563348) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 6272631650169745866760) (lf 5839167571) (lf 5839167571)) (node (lf 8389353531) (lf 9002956954059747770404) (lf 8389353531) (lf 8389353531))) (node (node (lf 10671595659) (lf 9150485872852442087464) (lf 10671595659) (lf 10671595659)) (node (lf 8389107741) (lf 88520081833996) (lf 8389107741) (lf 8389107741)) (node (lf 14698569931) (lf 9076536751577721241612) (lf 14698569931) (lf 14698569931)) (node (lf 3359023) (lf 9003083058147849257002) (lf 3359023) (lf 3359023))) (node (node (lf 3087335463) (lf 9150404811357684154414) (lf 3087335463) (lf 3087335463)) (node (lf 5771952199) (lf 1157518573728776228) (lf 5771952199) (lf 5771952199)) (node (lf 134155989721252) (lf 9002758783581515202574) (lf 134155989721252) (lf 134155989721252)) (lf 954870333990141982))) (node (node (node (lf 9597722763) (lf 7526974227183351070744) (lf 9597722763) (lf 9597722763)) (node (lf 792728653582860428) (lf 8855365006862502707272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556295) (lf 1071967772794011722) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177774944308) (lf 1107996566926999572) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 26939175854089) (lf 9372080982320913285148) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220149) (lf 9372063002007264231514) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 765686708007419912) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523735135) (lf 1044926379994939430) (lf 8523735135) (lf 8523735135))) (node (node (lf 10478164998020239958036) (lf 9371927866530652176424) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341879) (lf 88520215658510) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 9002776796880513089548) (lf 16980353181) (lf 16980353181)) (node (lf 3440975) (lf 1071984262045827140) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 9150512897748741242926) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1157518573862993958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 1107963581578117134) (lf 66527500509225) (lf 66527500509225)) (lf 1117009268907638868)))) (node (node (node (node (lf 106661890015364) (lf 7600761199080276983824) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318121808009) (lf 8855364995867386429492) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874296258696) (lf 891806195512819754) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389533773) (lf 747687700647411732) (lf 8389533773) (lf 8389533773))) (node (node (lf 112709673787531) (lf 6420223625954293252120) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 9298086866831360507980) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 630578719186059272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69277286588470) (lf 765702101170208804) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1946361877) (lf 8043708244528061857822) (lf 1946361877) (lf 1946361877)) (node (lf 16577454263) (lf 765686706262515720) (lf 16577454263) (lf 16577454263)) (node (lf 14430134471) (lf 639588114242846732) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 9076843010646034153510) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 9298059827641410191404) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1044923633766301710) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 9003083041655174840332) (lf 729121) (lf 729121)) (node (lf 3408249) (lf 9003083075740035301450) (lf 3408249) (lf 3408249)))) (node (node (node (lf 22541666230281) (lf 9297933711458680799248) (lf 22541666230281) (lf 22541666230281)) (node (lf 3892690987) (lf 9298239977124063477814) (lf 3892690987) (lf 3892690987)) (node (lf 129207314800843) (lf 108862456250436) (lf 129207314800843) (lf 129207314800843)) (node (lf 69276682272814) (lf 1071947978161569812) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7527046286980775231620) (lf 9372080980121890029592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 8855392031758801862734) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 738665108095533064) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 7748524313849688014884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100066162573446) (lf 9371765736944066543656) (lf 100066162573446) (lf 100066162573446)) (node (lf 16711622809) (lf 639588115115261964) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 945832893064839180) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 7748542331546732412970) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 9150566939844758159404) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 115454224113684) (lf 1630403) (lf 1630403)) (node (lf 1712289) (lf 7453223274187839537166) (lf 1712289) (lf 1712289)) (lf 878296495538143256))) (node (node (node (lf 110511187370117) (lf 9371864802941729341456) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 8855419042361449857082) (lf 3020251149) (lf 3020251149)) (node (lf 5167947789) (lf 945864784204152902) (lf 5167947789) (lf 5167947789)) (node (lf 132507192074449) (lf 134148203773972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911367) (lf 6420241642551826022428) (lf 96217938911367) (lf 96217938911367)) (node (lf 1491124) (lf 9372081013107238862932) (lf 1491124) (lf 1491124)) (node (lf 120410953392339) (lf 8560027915313891016712) (lf 120410953392339) (lf 120410953392339)) (node (lf 8322236474) (lf 9076870031144286797860) (lf 8322236474) (lf 8322236474))) (node (node (lf 14698127499) (lf 9298077839840896450600) (lf 14698127499) (lf 14698127499)) (node (lf 16980091067) (lf 1157533965281181708) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 7453232280287582666764) (lf 6241820701) (lf 6241820701)) (node (lf 3522871) (lf 1044943972181000260) (lf 3522871) (lf 3522871))) (node (node (lf 96218610196615) (lf 9150485876150976970798) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 1157533966891794468) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 7453250295785603809294) (lf 15638257831) (lf 15638257831)) (lf 927848737299611694))) (node (node (node (lf 1171595) (lf 8855139800492854706200) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 8855392028460266979400) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1157560357721391178) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641205973) (lf 1108000964973576212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849072136) (lf 7895981169550786134046) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 9372081032898448162936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 8560054936911655288840) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310388927) (lf 7453376409769309945894) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832345229) (lf 9372062974519473537064) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 1157515273717448718) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 1044912086343778316) (lf 6376054815) (lf 6376054815)) (node (lf 3424597) (lf 7748542346939895201862) (lf 3424597) (lf 3424597))) (node (node (lf 57727112241189) (lf 8855401021365870575662) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 1157533967026012198) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 8781541969884674048014) (lf 128108608430249) (lf 128108608430249)) (lf 1144046259834699888)))) (node (node (node (node (lf 90169349832837) (lf 6862900443329807499280) (lf 90169349832837) (lf 90169349832837)) (node (lf 128104447385737) (lf 9372080995515052818484) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 1157536166317735978) (lf 50033081294923) (lf 50033081294923)) (node (lf 8322416716) (lf 909817289648668692) (lf 8322416716) (lf 8322416716))) (node (node (lf 112709673787525) (lf 7600833261072361553944) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 9371900864724097204300) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 639585915219591176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204444672183) (lf 8560054952304818077732) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 141296371531784) (lf 3825541145) (lf 3825541145)) (node (lf 16577650887) (lf 639588117464072204) (lf 16577650887) (lf 16577650887)) (node (lf 3457297) (lf 909820588183814186) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 9150503889449974857772) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 1157559254183215118) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 78069889138702) (lf 1827033) (lf 1827033)) (node (lf 3506553) (lf 9076843034835289964626) (lf 3506553) (lf 3506553)))) (node (node (node (lf 39584029343753) (lf 7822203192758487072784) (lf 39584029343753) (lf 39584029343753)) (node (lf 102815948431499) (lf 7896107285733515526202) (lf 102815948431499) (lf 102815948431499)) (node (lf 8043708269824413548682) (lf 141300800766020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143362735) (lf 891806189405683732) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43432789811215) (lf 6641539521041959993372) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 8855419053356566134862) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 891787497707831304) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456441) (lf 9076689887159191650340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117659959279750) (lf 9150422822457658785832) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107371) (lf 738667307118895116) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 1107962482066096140) (lf 1794139) (lf 1794139)) (node (lf 3440927) (lf 9076707904856236048426) (lf 3440927) (lf 3440927))) (node (node (lf 810742502202318980) (lf 9298239971626505338924) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46184589230149) (lf 141303216979988) (lf 46184589230149) (lf 46184589230149)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163)) (lf 878288799225069596))) (node (node (node (lf 110512261177481) (lf 9372026932528314974224) (lf 110512261177481) (lf 110512261177481)) (node (lf 90671650296583557193433100) (lf 9372026955618059157562) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990906280989769868) (lf 1071965573770756166) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011731607728) (lf 1044943972181000212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7600770206283894702214) (lf 7895990175650529263644) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864357) (lf 9372026971011221946454) (lf 64325255864357) (lf 64325255864357)) (node (lf 119861130453186) (lf 6272640657369000624136) (lf 119861130453186) (lf 119861130453186)) (node (lf 1024093) (lf 7453250308979743342630) (lf 1024093) (lf 1024093))) (node (node (lf 14698373279) (lf 9150512894450206359592) (lf 14698373279) (lf 14698373279)) (node (lf 12684992669) (lf 945844441829752844) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 9002758782482003574796) (lf 14832853205) (lf 14832853205)) (node (lf 3506497) (lf 945866977925742660) (lf 3506497) (lf 3506497))) (node (node (lf 127004935774343) (lf 8855355985369596788782) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023109831) (lf 945846092506480676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 9002776797980024717326) (lf 16577781959) (lf 16577781959)) (lf 954870335869190202))) (node (node (node (lf 1663115) (lf 6346391613663047041048) (lf 1663115) (lf 1663115)) (node (lf 61026049810447) (lf 9298122893429356281928) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 1157559258746617938) (lf 131405666967755) (lf 131405666967755)) (node (lf 134705544077493) (lf 1099009158747635732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697059469) (lf 7379481342685233922078) (lf 114908697059469) (lf 114908697059469)) (node (lf 1396180759832100919) (lf 141302814277665) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1761367) (lf 945830694041976840) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 9002902911963730853926) (lf 2105473) (lf 2105473))) (node (node (lf 1288081172622204942) (lf 7822203208151649861676) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 17114325175) (lf 765700456868823054) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 7453376395475658784780) (lf 14967070927) (lf 14967070927)) (node (lf 3408225) (lf 8781596043866528170054) (lf 3408225) (lf 3408225))) (node (node (lf 57727112224777) (lf 9298140893534214635566) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 945847192018108454) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 8560199055398266290190) (lf 128108474212521) (lf 128108474212521)) (lf 6346364587667236257808)))) (node (node (node (node (lf 13355786375) (lf 7895918111459421437968) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 9371846809433940754486) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 49483258363979) (lf 1044928579017981985) (lf 49483258363979) (lf 49483258363979)) (node (lf 1957999) (lf 1098968476816801812) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 9297933715856727310360) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 9150566957436944203852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965263) (lf 639585918440816648) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371723990) (lf 891802890871013412) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14429708441) (lf 7822203205952626606120) (lf 14429708441) (lf 14429708441)) (node (lf 12416639145) (lf 1157536164036034568) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 8781289767206029213708) (lf 8120901705) (lf 8120901705)) (node (lf 3424531) (lf 1098971775351947306) (lf 3424531) (lf 3424531))) (node (node (lf 3489988645) (lf 9298086849239174463532) (lf 3489988645) (lf 3489988645)) (node (lf 2105533) (lf 141298384551956) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1044913185855012878) (lf 1810649) (lf 1810649)) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 7379517363785671557136) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053937981860438154) (lf 9371864826031473524794) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 141302814277700) (lf 1679437) (lf 1679437)) (node (lf 9372026984762365821102) (lf 1071950177184858132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 42884040736783) (lf 7600770212876601507868) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879686313) (lf 9372026966613175435342) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1071931485487005704) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302006923448) (lf 9002920925262728740900) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107194376) (lf 7600959370658021179432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 765688905285771276) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 7305649320498383061004) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457321) (lf 9076743933653255077930) (lf 3457321) (lf 3457321))) (node (node (lf 1026919682631049348) (lf 7600869301964008489006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 141303753916436) (lf 1630279) (lf 1630279)) (node (lf 128658297356482) (lf 7305658328797149446158) (lf 128658297356482) (lf 128658297356482)) (lf 878304192522305566))) (node (node (node (lf 7379454313395251101828) (lf 6346382606463792283672) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 9150503904843137646664) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239378572) (lf 945866977925742625) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727597867061) (lf 945866977925742612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 9150666044325327929434) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 7748380183268449107976) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754468700348) (lf 9002776811174164250662) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 119859250970780) (lf 9371909852132142661672) (lf 119859250970780) (lf 119859250970780)) (node (lf 4228341807) (lf 1157555955514064908) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 7453250294686092181516) (lf 14832804045) (lf 14832804045)) (node (lf 3424585) (lf 1044950569250865220) (lf 3424585) (lf 3424585))) (node (node (lf 1035927981531660455) (lf 7822347324439237607470) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 1157559255659610148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 945833992576860174) (lf 1908841) (lf 1908841)) (lf 927853686511222860))) (node (node (node (lf 42333143965709) (lf 7379409281792660979736) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 9298239987019668127816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 1157559260223012968) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117027413064843444) (lf 747687702660694052) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 97316510998665) (lf 9371729702649489375262) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639143) (lf 1157502079175065608) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 8781541966586139164680) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105599) (lf 8781559997477323096102) (lf 2105599) (lf 2105599))) (node (node (lf 1302671) (lf 9297942734051098345516) (lf 1302671) (lf 1302671)) (node (lf 9371806279240076607646) (lf 891801246435426318) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587351) (lf 9076689873965052117004) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 9372026949020989390894) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 1157555957258895398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 8560235084195285319694) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1138823) (lf 5829873768000938803216) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 7527172400960118521908) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874766045382) (lf 93469293445162) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040943787) (lf 9003056021156922195982) (lf 16040943787) (lf 16040943787))) (node (node (lf 41784394874893) (lf 9150296712871999160344) (lf 41784394874893) (lf 41784394874893)) (node (lf 131403519221903) (lf 7822347340931912024140) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 630578715964833800) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440148023) (lf 8781397866791225835556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 7600959365160463040542) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577388711) (lf 747672307484598280) (lf 16577388711) (lf 16577388711)) (node (lf 16577667287) (lf 8781596009781667708936) (lf 16577667287) (lf 16577667287)) (node (lf 3449251) (lf 9002956955159259398182) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 9297996777246626889772) (lf 270367) (lf 270367)) (node (lf 466977) (lf 1157536164438687758) (lf 466977) (lf 466977)) (node (lf 778273) (lf 8781695091172493295628) (lf 778273) (lf 778273)) (node (lf 3482023) (lf 8781596046065551425610) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 7527046280379342618640) (lf 1630343) (lf 1630343)) (node (lf 31888924573739) (lf 9371909859828724056118) (lf 31888924573739) (lf 31888924573739)) (node (lf 113813212455051) (lf 1157559256062263338) (lf 113813212455051) (lf 113813212455051)) (node (lf 69276749652046) (lf 909818389160312852) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 7526974222789667537028) (lf 9371864807339775852568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 9298276018015710412876) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 8781289765007005958152) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 1098968476817063972) (lf 2039929) (lf 2039929))) (node (node (lf 14429708423) (lf 7379517376979811090472) (lf 14429708423) (lf 14429708423)) (node (lf 16711622837) (lf 1157555955245629448) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 76970377510924) (lf 14564384921) (lf 14564384921)) (node (lf 3522841) (lf 8781541985277836836906) (lf 3522841) (lf 3522841))) (node (node (lf 99517145063557) (lf 9150548925446248644652) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 17247535124) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 6272631653468280750094) (lf 2105561) (lf 2105561)) (lf 927848735286345744))) (node (node (node (lf 92918464454789) (lf 7896125277042280857616) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 9150548933142830039098) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 909835981346619425) (lf 5167996941) (lf 5167996941)) (node (lf 7584211025) (lf 115454224400404) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938927759) (lf 9297870667660967264284) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 9298239993616737894484) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 738665110243147784) (lf 6107603027) (lf 6107603027)) (node (lf 8523571259) (lf 9076743930354720194596) (lf 8523571259) (lf 8523571259))) (node (node (lf 12550660253) (lf 9298059825442386935848) (lf 12550660253) (lf 12550660253)) (node (lf 12685107381) (lf 141296639967244) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 6272640659568023879692) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506479) (lf 9076897056040585953322) (lf 3506479) (lf 3506479))) (node (node (lf 3624206375) (lf 7600896323561772761134) (lf 3624206375) (lf 3624206375)) (node (lf 5772001351) (lf 90164517175329) (lf 5772001351) (lf 5772001351)) (node (lf 16040927463) (lf 9076545759876487626766) (lf 16040927463) (lf 16040927463)) (lf 954870334661230632))) (node (node (node (lf 1155211) (lf 7600761203478323494936) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 9150512912042392404040) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 43435743043599) (lf 1157555959674814538) (lf 43435743043599) (lf 43435743043599)) (node (lf 65978550091828) (lf 1044950569250865172) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 82208726765350394861289480) (lf 7379472335485979164702) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443154597) (lf 9298276037806919712880) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 7305676339897124077576) (lf 134705007206611) (lf 134705007206611)) (node (lf 8523735103) (lf 1071947978161815590) (lf 8523735103) (lf 8523735103))) (node (node (lf 10478164998020239958028) (lf 9298239969427482083368) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341855) (lf 141296773791758) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 9076563773175485513740) (lf 6376087639) (lf 6376087639)) (node (lf 3457359) (lf 1108013059601662020) (lf 3457359) (lf 3457359))) (node (node (lf 26940786663461) (lf 9298086850338686091310) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 91270270189606) (lf 1646665) (lf 1646665)) (node (lf 65978214719560) (lf 7453376396575170412558) (lf 65978214719560) (lf 65978214719560)) (lf 1144034165206794330)))) (node (node (node (node (lf 9463472261) (lf 7895909104260166680592) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 8855419039062914973748) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 1157533967294447658) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389533741) (lf 765702099425329172) (lf 8389533741) (lf 8389533741))) (node (node (lf 112711552835723) (lf 6420241640352802766872) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 9371873843126332932172) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 7748263089678137262088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 65978684325942) (lf 7305676355290286866468) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 5704491029) (lf 8855419026968287068190) (lf 5704491029) (lf 5704491029)) (node (lf 16577388711) (lf 765700456466169864) (lf 16577388711) (lf 16577388711)) (node (lf 16577650899) (lf 6051171644292049518604) (lf 16577650899) (lf 16577650899)) (node (lf 3383707) (lf 9003083055948826001446) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 7600977387255553949740) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 1157552657113350158) (lf 1564857) (lf 1564857)) (node (lf 663585) (lf 738668406630416398) (lf 663585) (lf 663585)) (node (lf 3424633) (lf 9076870052035007725642) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 6862972500923845558288) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082665643) (lf 9372026953419035902006) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439435) (lf 141300532297796) (lf 120410416439435) (lf 120410416439435)) (node (lf 140203907735787) (lf 1098969576328445972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7527046286980976582788) (lf 6198817663272125448220) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288670225) (lf 8855401038958056620110) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 747672307484491784) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 8560181053094384680996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117658348617862) (lf 7379535391378320605224) (lf 117658348617862) (lf 117658348617862)) (node (lf 1531963) (lf 725157614727577612) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1044912086343385100) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 8560199070791429079082) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 9298140892434703007788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 115459526115348) (lf 1663171) (lf 1663171)) (node (lf 9445732885817342951584) (lf 7748371179367729233934) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 878297595049787416))) (node (node (node (lf 110512261111941) (lf 7896134284241535614992) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288703013) (lf 9150566947541339553850) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 1157540566243360838) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 135247849619476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113811198697607) (lf 9297933718055750565916) (lf 113811198697607) (lf 113811198697607)) (node (lf 1523892) (lf 9298140915524447191126) (lf 1523892) (lf 1523892)) (node (lf 981902380739748034) (lf 8781388844198808289288) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8456454202) (lf 9076897052742051069988) (lf 8456454202) (lf 8456454202))) (node (node (lf 14698373277) (lf 9371864816135868874792) (lf 14698373277) (lf 14698373277)) (node (lf 12685058221) (lf 909815644810723340) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 7748380185467472363532) (lf 8389369933) (lf 8389369933)) (node (lf 3408193) (lf 1071965570347876420) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 9371846805035894243374) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 909817295487451172) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 7748398200965493506062) (lf 16577847527) (lf 16577847527)) (lf 954870335063883822))) (node (node (node (lf 11476787339) (lf 9297861658262689251352) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 9298113886230101524552) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1157552661676752978) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205941) (lf 1071984262045827092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82209907429036952849055752) (lf 8043555122140730982430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 141296371245064) (lf 1499191) (lf 1499191)) (node (lf 134154915848402) (lf 8781415865796572561416) (lf 134154915848402) (lf 134154915848402)) (node (lf 1153061708850118878) (lf 7748524314949199642662) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14832607389) (lf 9372080988917983051816) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 747686058359308302) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 1071933684510654476) (lf 8523604047) (lf 8523604047)) (node (lf 3539285) (lf 8781560015069509140550) (lf 3539285) (lf 3539285))) (node (node (lf 57727112241161) (lf 9150548926545760272430) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 909818394999078950) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 9002902898769591320590) (lf 132506789388489) (lf 132506789388489)) (lf 1144052856904466556)))) (node (node (node (node (lf 9597689991) (lf 7379409277394614468624) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 8855337975369133785142) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 49483258363979) (lf 945849385739436065) (lf 49483258363979) (lf 49483258363979)) (node (lf 8322416684) (lf 945846087204503572) (lf 8322416684) (lf 8322416684))) (node (node (lf 95118293082253) (lf 7895981166252251250712) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 8855401037858544992332) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 6051171642093026263048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775308983) (lf 8781415881189735350308) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801155093) (lf 7527046293573482151976) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 891801246032773128) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 7305550241306580729868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490065) (lf 945849385739649066) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 9298077842039919706156) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1107974028549603342) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 891790796242714638) (lf 1827025) (lf 1827025)) (node (lf 3539321) (lf 9003083080138081812562) (lf 3539321) (lf 3539321)))) (node (node (node (lf 39585103085577) (lf 7895990169053459496976) (lf 39585103085577) (lf 39585103085577)) (node (lf 129205167038635) (lf 8855337977568157040698) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 115454224400417) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762366017742) (lf 909820588183601172) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43433863553039) (lf 6862900449926877265948) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 9371927887421373104206) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 909801896485748744) (lf 16174948557) (lf 16174948557)) (node (lf 136905641238745) (lf 7748542328248197529636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 9297996775047603634216) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 1157515273583230988) (lf 12819325099) (lf 12819325099)) (node (lf 6241869899) (lf 6125057699778824273932) (lf 6241869899) (lf 6241869899)) (node (lf 3473695) (lf 8560235099588448108586) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682631073957) (lf 9372026947921477763116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5100863557) (lf 134148203487252) (lf 5100863557) (lf 5100863557)) (node (lf 1925351) (lf 9076536752677232869390) (lf 1925351) (lf 1925351)) (lf 954870333855924252))) (node (node (node (lf 110512261243017) (lf 9372080975723843518480) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 9298276008120105762874) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260748) (lf 1157555959406379078) (lf 114362968260748) (lf 114362968260748)) (node (lf 1153054011328954544) (lf 1071965570347876372) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7600842263877932630150) (lf 9371765730346996776988) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 9298276023513268551766) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 747672309497905160) (lf 1744981) (lf 1744981)) (node (lf 1024061) (lf 7748398214159633039398) (lf 1024061) (lf 1024061))) (node (node (lf 14698373259) (lf 9298113868637915480104) (lf 14698373259) (lf 14698373259)) (node (lf 16980091053) (lf 1157540562351046668) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 9076545758776975998988) (lf 14832853197) (lf 14832853197)) (node (lf 3522881) (lf 1071967769371164740) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 9150503890549486485550) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 1157540563961659428) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 9076563774274997141518) (lf 16577781927) (lf 16577781927)) (lf 927851487487967304))) (node (node (node (lf 13624500363) (lf 6420178589958019465240) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 9371909869724328706120) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1157560358258262098) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982748884) (lf 1108016358136594452) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 97316511015049) (lf 7527055295275178770462) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 141303216980001) (lf 12416639143) (lf 12416639143)) (node (lf 65426915254343) (lf 1044909887320522760) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056895) (lf 9076689888258703278118) (lf 1056895) (lf 1056895))) (node (node (lf 1288081174635479071) (lf 7895990184446622285868) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12819226783) (lf 1157518572252381198) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 7748524300655548481548) (lf 17114587355) (lf 17114587355)) (node (lf 3440993) (lf 9002956972751445442630) (lf 3440993) (lf 3440993))) (node (node (lf 89462576903014139050622984) (lf 9371927869829187059758) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 945847189870624806) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 8781559984283183562766) (lf 132506789159081) (lf 132506789159081)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1171591) (lf 8043492064049366286352) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123400) (lf 9371864823832450269238) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6040420427) (lf 1157552658992398378) (lf 6040420427) (lf 6040420427)) (node (lf 69826572574799) (lf 1107975676205760532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479093893) (lf 7600842268271616311320) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 9298140910026889052236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465169) (lf 7305550239107557474312) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371723958) (lf 909817289648930852) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12282175623) (lf 7895990182247599030312) (lf 12282175623) (lf 12282175623)) (node (lf 12416639129) (lf 945844441561317384) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 9002650696090946486284) (lf 8120901657) (lf 8120901657)) (node (lf 3408153) (lf 1107978974740906026) (lf 3408153) (lf 3408153))) (node (node (lf 3490021413) (lf 9371873825534146887724) (lf 3490021413) (lf 3490021413)) (node (lf 1515697) (lf 93461307203604) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 1071934784021889038) (lf 1810641) (lf 1810641)) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 9371765723749927010320) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204810) (lf 8855364999165921312826) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535388921925) (lf 141303216980036) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762097385646) (lf 1098971775351734292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96216999387275) (lf 7822131141761518780444) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 9298276019115222040654) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1098953083653881864) (lf 16174948497) (lf 16174948497)) (node (lf 9445854496202495295672) (lf 9076707901557701165092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563877001) (lf 7896107275837910876200) (lf 14563877001) (lf 14563877001)) (node (lf 8389107771) (lf 765700456734605324) (lf 8389107771) (lf 8389107771)) (node (lf 14832853203) (lf 7453223273088327909388) (lf 14832853203) (lf 14832853203)) (node (lf 3506473) (lf 8781695107665167712298) (lf 3506473) (lf 3506473))) (node (node (lf 1368103) (lf 7379517380278345973806) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 747687700647411745) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 7453232281387094294542) (lf 16443580645) (lf 16443580645)) (lf 900827138461597726))) (node (node (node (lf 7379454317793297612932) (lf 6420169582758764707864) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 9298077857433082495048) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 945866983227408458) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1044946171204288532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 9150666010240467468316) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 9298239996915272777818) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045637) (lf 8560036922513145774088) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089087) (lf 891803990382641190) (lf 2089087) (lf 2089087))) (node (node (lf 119859250954378) (lf 8855419032465845207080) (lf 119859250954378) (lf 119859250954378)) (node (lf 4228341791) (lf 1098955282677243916) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 7748398199865981878284) (lf 16980353237) (lf 16980353237)) (node (lf 3457353) (lf 1071972167417741380) (lf 3457353) (lf 3457353))) (node (node (lf 1035923583082487942) (lf 7896134300734210031662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1157560355171254308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1044913185855406094) (lf 66528037642313) (lf 66528037642313)) (lf 954875284275494988))) (node (node (node (lf 42334217707533) (lf 7526983234382605828120) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510375) (lf 9372026963314640552008) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 1157560359734657128) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041811574325428) (lf 7305658340891777351716) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114910844559501) (lf 7379517371482252951582) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819292327) (lf 725157614459142152) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415315) (lf 9076689871766028861448) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105597) (lf 9002920926362240368678) (lf 2105597) (lf 2105597))) (node (node (lf 1564831) (lf 9371729710346070769708) (lf 1564831) (lf 1564831)) (node (lf 516153) (lf 1157533965415399438) (lf 516153) (lf 516153)) (node (lf 17114587343) (lf 7748542315054057996300) (lf 17114587343) (lf 17114587343)) (node (lf 3539297) (lf 9076843028238220197958) (lf 3539297) (lf 3539297))) (node (node (lf 101716168335525) (lf 9298276001523035996206) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1157559255793827878) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 8781596013080202592270) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 1597575) (lf 6198808649475800924176) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 8855355988668131672116) (lf 128105521160359) (lf 128105521160359)) (node (lf 972891882211819656) (lf 141298653233194) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15772246187) (lf 9003083042754686468110) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 9297870665461944008728) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015105904807) (lf 8855365009061525962828) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 6124949611188743929864) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826975031351) (lf 9002758795676143108132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 679957) (lf 7600977379558972555294) (lf 679957) (lf 679957)) (node (lf 2023607) (lf 747686057956655112) (lf 2023607) (lf 2023607)) (node (lf 14967038163) (lf 9002956938666584981512) (lf 14967038163) (lf 14967038163)) (node (lf 3482023) (lf 9076743931454231822374) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 7527172396562072010796) (lf 270365) (lf 270365)) (node (lf 401441) (lf 945844441963970574) (lf 401441) (lf 401441)) (node (lf 761937) (lf 9003056020057410568204) (lf 761937) (lf 761937)) (node (lf 3506545) (lf 9002956974950468698186) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13356032135) (lf 7600833256674315042832) (lf 13356032135) (lf 13356032135)) (node (lf 3087368235) (lf 8855419040162426601526) (lf 3087368235) (lf 3087368235)) (node (lf 129207314784459) (lf 1107978977626996778) (lf 129207314784459) (lf 129207314784459)) (node (lf 69276749652014) (lf 945847186716147732) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 7527046280383705464964) (lf 7896134288639582126104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 9372062994310682837068) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 9002650693891923230728) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 1107975676206022692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905055) (lf 8855256902879259574312) (lf 14429905055) (lf 14429905055)) (node (lf 12416524441) (lf 1157559253780561928) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 891789696731086860) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 9002902914162754109482) (lf 3375389) (lf 3375389))) (node (node (lf 125906229469349) (lf 9298122878036193493036) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105505) (lf 111061479538708) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 738668408778031118) (lf 1777825) (lf 1777825)) (lf 878287699444989976))) (node (node (node (lf 110510650499205) (lf 8855355968876922372112) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 9298122885732774887482) (lf 3020251173) (lf 3020251173)) (node (lf 5436448837) (lf 909835987185123398) (lf 5436448837) (lf 5436448837)) (node (lf 7584210993) (lf 127550328700948) (lf 7584210993) (lf 7584210993))) (node (node (lf 113810124972175) (lf 9371657643955939688476) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856885) (lf 9372026969911710318676) (lf 12550856885) (lf 12550856885)) (node (lf 6107619411) (lf 7453223270889304653832) (lf 6107619411) (lf 6107619411)) (node (lf 8456732762) (lf 8781695104366632828964) (lf 8456732762) (lf 8456732762))) (node (node (lf 14698143901) (lf 9371846801737359360040) (lf 14698143901) (lf 14698143901)) (node (lf 12685107373) (lf 891789696731193356) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 747674508521160716) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 909835981346619460) (lf 3391797) (lf 3391797))) (node (node (lf 3624255527) (lf 7600959373956556062766) (lf 3624255527) (lf 3624255527)) (node (lf 118211393167559) (lf 90170758561828) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 765690006542303246) (lf 16577798375) (lf 16577798375)) (lf 878297596391964716))) (node (node (node (lf 11476770955) (lf 7895909108658213191704) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 9371873840927309676616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 1098989370558283850) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177573347380) (lf 1071972167417741332) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 82209907356971112272592904) (lf 7527046288075924013086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702591025317) (lf 9372063014101892137072) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 7453250292487068925960) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975227967) (lf 1098969576328691750) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85837127663781805736230924) (lf 9372026945722454507560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 738668406630522894) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 891789696731480076) (lf 8523604059) (lf 8523604059)) (node (lf 3490127) (lf 1099009158747635780) (lf 3490127) (lf 3490127))) (node (node (lf 31338833174565) (lf 9371873826633658515502) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 141298384797734) (lf 44535120453701) (lf 44535120453701)) (node (lf 61579698176040) (lf 7748524301755060109326) (lf 61579698176040) (lf 61579698176040)) (lf 1117024662070427760)))) (node (node (node (node (lf 11074084997) (lf 6346391609265000529936) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 9298140896832749518900) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 909820588183601185) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7583932461) (lf 90164517175316) (lf 7583932461) (lf 7583932461))) (node (node (lf 86321394720901) (lf 7379472332187444281368) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 8855392030659290234956) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781587041621250719886) (lf 8559919828922833928200) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69277219209270) (lf 7453250307880231714852) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 5704687637) (lf 9150666011339979096094) (lf 5704687637) (lf 5704687637)) (node (lf 8120639543) (lf 1157518571849728008) (lf 8120639543) (lf 8120639543)) (node (lf 14967038151) (lf 6124958620587021942796) (lf 14967038151) (lf 14967038151)) (node (lf 3408145) (lf 9076897053841562697766) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 8043699245025388494892) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157555955648282638) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 747675606019375118) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 8781695129655400267858) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 7379481334988652527632) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218878664843) (lf 9372062982216054931510) (lf 96218878664843) (lf 96218878664843)) (node (lf 129207314768011) (lf 111055641018401) (lf 129207314768011) (lf 129207314768011)) (node (lf 140203773485263) (lf 1107976775717404692) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 6346391615862070296604) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9150548944137946316878) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 765686706262409224) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554793) (lf 8781541981979301953572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117659959279768) (lf 8043618178033072422952) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685107371) (lf 1157503178955145228) (lf 12685107371) (lf 12685107371)) (node (lf 14564270233) (lf 1071933684510261260) (lf 14564270233) (lf 14564270233)) (node (lf 3359007) (lf 8781559999676346351658) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565637) (lf 9371927868729675431980) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 141301337702420) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 8560027918612425900046) (lf 1892581) (lf 1892581)) (lf 878304192119652376))) (node (node (node (lf 92919001391241) (lf 8043708236831480463376) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009381) (lf 9150666026733141884986) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849485) (lf 1044943976006484038) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731804368) (lf 909835981346619412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 113811198828687) (lf 7527055294175667142684) (lf 113811198828687) (lf 113811198828687)) (node (lf 1523894) (lf 9371927891819419615318) (lf 1523894) (lf 1523894)) (node (lf 117661972979906) (lf 9002749773083725561864) (lf 117661972979906) (lf 117661972979906)) (node (lf 2072701) (lf 765703200681836582) (lf 2072701) (lf 2072701))) (node (node (lf 12550660235) (lf 7896134297435675148328) (lf 12550660235) (lf 12550660235)) (node (lf 12685058205) (lf 1157536164304470028) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 8560036924712169029644) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 1098987168514752580) (lf 3440961) (lf 3440961))) (node (node (lf 100616656707719) (lf 7600977388355065577518) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 1157536165915082788) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8560054940210190172174) (lf 16040911047) (lf 16040911047)) (lf 1144021519950659638))) (node (node (node (lf 13624270987) (lf 9371648634557661675544) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 8855401035659521736776) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1157555960211685458) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641074869) (lf 1099005860212703252) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724190736521) (lf 8855211861385427648542) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 17247535137) (lf 65424767508519) (lf 65424767508519)) (node (lf 134155184283858) (lf 9002776794681489833992) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153061708849987774) (lf 8560181054193896308774) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 990895282853224588) (lf 7527055302971760164908) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 1157516373229092878) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1098955282677530636) (lf 8523603999) (lf 8523603999)) (node (lf 3359067) (lf 9002920943954426413126) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128485) (lf 9371909855430677545006) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 1157536166049300518) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 9076689875064563744782) (lf 136904835899593) (lf 136904835899593)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1122439) (lf 7526983229984559317008) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 9150485880549023481910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 49483258363979) (lf 945849391041364010) (lf 49483258363979) (lf 49483258363979)) (node (lf 7516815404) (lf 1044925280483049492) (lf 7516815404) (lf 7516815404))) (node (node (lf 112710479126669) (lf 8043555118842196099096) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458745999) (lf 9298122895628379537484) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 6124958618387998687240) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 9002776810074652622884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801187861) (lf 7379481348182792060968) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 1157533965012746248) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 7453124193896525578252) (lf 8120901719) (lf 8120901719)) (node (lf 3522833) (lf 1044928579018194986) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 1157560353694859278) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 909805195020632078) (lf 2105567) (lf 2105567)) (node (lf 3416479) (lf 9076870056433054236754) (lf 3416479) (lf 3416479)))) (node (node (node (lf 39585103151113) (lf 8043564121643404345360) (lf 39585103151113) (lf 39585103151113)) (node (lf 837765199746654346) (lf 8043699252721969889338) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058123378647646346) (lf 141301337702468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372026984762366017710) (lf 945849385739436052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43433863667727) (lf 7379409283991684235292) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9150666037728258162766) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 945830694041583624) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812360888) (lf 8560199067492894195748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573028833030774804) (lf 9371783751342576058408) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564859) (lf 747686058225090572) (lf 1564859) (lf 1564859)) (node (lf 6107586635) (lf 6272631652368769122316) (lf 6107586635) (lf 6107586635)) (node (lf 3522847) (lf 8781596028473365381162) (lf 3522847) (lf 3522847))) (node (node (lf 1026915284316102788) (lf 9298276000423524368428) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5637734469) (lf 141303619682324) (lf 5637734469) (lf 5637734469)) (node (lf 1892547) (lf 6272640660667535507470) (lf 1892547) (lf 1892547)) (lf 878296495940796446))) (node (node (node (lf 6198790635083801870468) (lf 5829873772398985314328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 9372062984415078187066) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 1157559257941311558) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007157) (lf 1098987168514752532) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581174406) (lf 9371864809538799108124) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987297813) (lf 9372062999808240975958) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 7305658325498614562824) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754468896956) (lf 8560054953404329705510) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 102265185861770) (lf 8855401018067335692328) (lf 102265185861770) (lf 102265185861770)) (node (lf 16980091037) (lf 1157552656979132428) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 765688907030675468) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 1098989367538040900) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 9298077843139431333934) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173319) (lf 1157552658589745188) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 891790796243107854) (lf 15503777959) (lf 15503777959)) (lf 1080973874818842696))) (node (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 8855419050058031251528) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1157555961688080488) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982748852) (lf 1108019656671526932) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 114908697059465) (lf 7822203200455068467230) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515703) (lf 141303619682337) (lf 1515703) (lf 1515703)) (node (lf 65426781003847) (lf 1071931485487398920) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 7748542329347709157414) (lf 1056889) (lf 1056889))) (node (node (lf 10551960982613844549646) (lf 8855220876281263800364) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 88520216051726) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 8560181039900245147660) (lf 14967070879) (lf 14967070879)) (node (lf 3473761) (lf 9076743949046417866822) (lf 3473761) (lf 3473761))) (node (node (lf 89464347826477860678582280) (lf 9150666020136072118318) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877828) (lf 1157540564095877158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063176) (lf 9002920913168100835342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 6862873421732043227152)))) (node (node (node (node (lf 11208351879) (lf 8855148803294062952464) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 7896134305132256542774) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6040436811) (lf 1071950177184858145) (lf 6040436811) (lf 6040436811)) (node (lf 69826572574767) (lf 765703198936973332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 9371765728147973521432) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 9150666036628746534988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 7453124191697502322696) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371592886) (lf 945846087204765732) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14429659271) (lf 8855220874082240544808) (lf 14429659271) (lf 14429659271)) (node (lf 16711622839) (lf 1044923633363648520) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 9076437672385918910476) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 7453376411968333201450) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 9298113870836938735660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 93469293232148) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 1098956382188765198) (lf 2105565) (lf 2105565)) (lf 878285499884830736))) (node (node (node (lf 92919001325703) (lf 7600959357463881646096) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053944579064422538) (lf 8855392020763685584954) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132458688581) (lf 134148203773985) (lf 51132458688581) (lf 51132458688581)) (node (lf 9372022478413690945710) (lf 1107978974740693012) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113809185431691) (lf 7895918118056491204636) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686381) (lf 9372062995410194464846) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1107960283042840584) (lf 1728595) (lf 1728595)) (node (lf 8523849819) (lf 8560235096289913225252) (lf 8523849819) (lf 8523849819))) (node (node (lf 119309428007049) (lf 8043681228427855724584) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 1157518572118163468) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 7748371178268217606156) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 9003056036550084984874) (lf 3522857) (lf 3522857))) (node (node (lf 30239724216359) (lf 7600878309163263246382) (lf 30239724216359) (lf 30239724216359)) (node (lf 47284235075655) (lf 1157516374705487908) (lf 47284235075655) (lf 47284235075655)) (node (lf 15638241445) (lf 7748380186566983991310) (lf 15638241445) (lf 15638241445)) (lf 918841536971112478))) (node (node (node (lf 7379454317793767399558) (lf 6862891440528599253016) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6936768500368374268044) (lf 9371864833728054919240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806795) (lf 1157540566511796298) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329169461) (lf 1071967769371164692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854093) (lf 9298239962830412316700) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443187381) (lf 9372026973210245202010) (lf 16443187381) (lf 16443187381)) (node (lf 64327135043605) (lf 9002758780282980319240) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800687) (lf 909818389160558630) (lf 8523800687) (lf 8523800687))) (node (node (lf 119859250970762) (lf 9150566937645734903848) (lf 119859250970762) (lf 119859250970762)) (node (lf 8523341883) (lf 1157559254048997388) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 8560054939110678544396) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 1098993765584617540) (lf 3490121) (lf 3490121))) (node (node (lf 1035927981128999046) (lf 8043708253324154880046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 765703198936973345) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 1071934784022282254) (lf 66528037642281) (lf 66528037642281)) (lf 1144026468625399884))) (node (node (node (lf 42334217805837) (lf 7822131139562495524888) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 9298276015816687157320) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1157559260625666158) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 7453232293481722200100) (lf 2023543) (lf 2023543))) (node (node (lf 7674566190327676371080) (lf 7379535385880762466334) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564855) (lf 1157503178686709768) (lf 1564855) (lf 1564855)) (node (lf 14564384979) (lf 7748542312855034740744) (lf 14564384979) (lf 14564384979)) (node (lf 2105593) (lf 9076707902657212792870) (lf 2105593) (lf 2105593))) (node (node (lf 14966579343) (lf 9297969755648862617644) (lf 14966579343) (lf 14966579343)) (node (lf 516145) (lf 909805195020738574) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 8560235083095773691916) (lf 14966972575) (lf 14966972575)) (node (lf 3375473) (lf 9003083073541012045894) (lf 3375473) (lf 3375473))) (node (node (lf 92919941079177) (lf 9372062977818008420398) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 1107976778603741222) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579047833768) (lf 9002956941965119864846) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 8043465042451602014224))))))
set_option maxRecDepth 524288 in
private def p34309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c1758a08a0e71ca43cb871c9463276405a8a8c945f05044524a2d803e040a510c3a107360baa50ec3a5073628740d5800d04d128762d483a7074a0e6c0058a1b033e016c044810100da099250dc3a5073609a4033826094071c0437f8c7b17b6084c300c6010b5e17fa495cb1716260fac590475d8f0a1d7246ac3a50742085c10e889f801e3ee241ec5a90b3e116a1e7c70b0e7d00fe1e78fdd007d1f3e10981b6879f1bec3808a2d0dfa28c4510892b0b7a1bfc37e8701079e17dc33b85cb0c02195c37d87cf074a0e841cd9047033e00a4130826900ce003441e8981113d20f603b86fb0e0228b437f8a2f079e286c2ee851b094a1bcc18b86ad0f1a1c1450181890e22235404a883d056203b2501c0770df61c0451686ff145e0f3c50d85dd0a361bf4518907f0c1620f404c8a1c930341b4005492b8df61c0451686fd14621bfc51783cf143617743058a1d0c1a260432b851b0f9e16941d383a1125601dc04c80a1011a20f446a907f062e280a495c6fb0e0228b437f8a2f079e286c2ee8bb10dfa28c43058a1d0c1a26043e785a90b4a167c1d383a507420e6c134826508ae05bc03a88d51256280e44f8933028124ae0ca86fb0e0228b437f8a2f079e286c2ee851b0de60c5c08886ad14061e440cf870712561cec157803103f128863068980807f1bf437d8a310dfe28bc5108701145a0f3c50d85dd0f9e16a42cf83a10c162874228845b00d201dc30689810132027c050883d11aa421c18a8317062224ac44f8a03001600fc0119046879f1bec3808a2d0dfa28c41e7907a974313a4512c50b02610f3e37d8701145a0f3c495907900521bf451885a5074e0e84306907713010f3e83c80290df61bfc5178701145a1bf451887cf0b5216942cf83a10c1a41d44c09073107a114422d840f080e01a403b809f0142176c46a83cf20fe196c5018ba1208d0f3e37d86ff145e1f3c28b8a25079e002a83fc6fd0df628c41a1855103161bfc51786f320fd421e37e86fb14620d0c2a8818b0dfe28bc37986590a3241fe356907f0f154216039800aa10703b4388870521031c7c09c50798df61c0451686fd146216a42cf860d0c16260450e845b00ee0264050883d11aa062c1588551068641e4387907f8e061ca40b250758df61bfc51785a5074e0e8418b907f20e941e603b8099107a062c83c507f862a0c5c4958055113d41f62d283a70742050283dc60b143941e625480eca0ef41cc41e802b20eb050444f50738b520e9c1d28099020941c6020804d00152eee0358fbe8c7b2eec3538bb08c7718f42da863aa0df0ce4167506d8b4a0e9c1d08017028141ae038800aa0d317047e24a9b8e021bfc54d860b15b5419e035815ea0cb173c1f1506382f60562830c6ff0df6173434d505f80ca002a82ec4430839416e2d485a5001a103a82cc0030b3e0e9c1cd815920af023c0b75055874a0e4c01380210531414e1d283930046007414c50518a160f8a827c02507c54136035800aa0970b5c0ce50499766041c63750318576067c81850478576067c10a45658dee145c2b2858e87c70eac1f150458966101a814c5970df640a2821c1490015410603280a6a07f063c1a48367075140f615982648ef30da43bc46558e0212e432a503b839608525a1cb43168a0ea281cc55b08a540de3808654a06b108424650338c8618a2482c905016a02cc4794905920a02c44e35031842a087c817c5cb03c140b60cf821ea0570eac1e5800aa053123424986030c6d409e30485baa04b019405150238e161df2810c7050f19407e2c787290f2e1dca3bcc22d03960a62384c7090ef2163a80ec7970e8d406e10e8027081940665e48bc70751405e17e82cea02b221c32d88848e930aec1a6819f04bd1cae0b382db0e561e3c3a4501397322e6c1d44be197c22f8c1d44ba1804e002a5cfcb9f17420ea2808c605201f17342dd500d875a181c21c43db87560f6a374c6f50dd1402e3cb87288ea31be432483890f061e143a850098b8216ea803c7010dfa1bec560861f1571401637e8fc313ad400e138827716e9400638086fd0df628044fd860b13b13ffe1d283930c06181c14d49338b52167c00b800b001a116a498c5a9074e0e9404c8100925b1c0437f8933125a17744984ffd84d608aa7fdc26f04553fc638086ff1fe13fe6285802502653fde00781b69feb119420f4ff38e021bfc2fb83e5078128a638086ff0bc2178c5144ff18bc2178c5684fef89ae0ee27f6c01700153fae13882269fd309dc0e34fe79906135c6214fe587d60f027f1c115176d3f86222841c9fbf16bc38086ff0b5216942e484070c013f762d2859f09e13f6e01e81029fb303bc00a806301a93f5e34389fe9fab0c1c34f4fc58dfe1bf417286769f871c0437e8fc51f853f4e5e781eb18c13f467e382ce9f9f018c010800a9f9b110420e4fcb8dfe1bec284869a9f93078c0e14fc785da071a7e2c7010dfa183c30889f89f8725ec30589769f83018c7dfc01d00153ef600685b91f77018c7dcc01500153ede1238bd89f6b018c0054fb388820ee27d8c24703393ebe37f86fd1376278c32d89e49f5b142c2694fab8c1e184456e4fa98e021bec14586369f4f09c41154fa584e2071a7d1cc1d04e231da7d0c463083d3e7e25282af0bc219227cec3a50742072410b4f9b8b5216947ccc3c70809) (ReplayFast.packedGroup 6 0x31842318c76a03b0c3434e41678686059a495c3110d59235e46b892b185a0fcc61d47138e021bec38985dd20f51c4e38086fb203a29f2383c7070e251cbe3cc872ea13f02fc005470d8b1e1dc4386872f02e9427603a800aa137142c2675073827641cc0b3509983fe41da84bc6ff0df6144c34d49978112002a46bc92b07ea235a3efc7010dfa1bec3ef899715d142561d2839b146309a43ef8a30a11f0044846c069001541fe50d800aa0f7178c4b350778b8206e2425c96d0bba212a83acc43088231aa80ec5df128d2bb60178b20954f1bf437d86ff15d61c0457485a90b4a103c54185dd005a2c82551ca010c422b02518c6fd0df61c0457483a5073609a44cbc60f13711f7e38086fb0fbd235e1f68c50914b1c0437f86010df62b9c454896714fa178c425c03116411f7e3058611136909e638086ff0b5216941d283a1042a101c2e585f6823b04745768657211601dc80e85db04f21bfc37d8aa70e022a8c37985a90b2e0e941d087df20da22940c4851d0d5a1e3438287110f02235c516884b056212a407680e90c9200a4057861b042a009c0e584931461235e3ef901d15da16f413c86fb0e022a8c37e8aa90c1a265c50d839b074a098437f83930bf216d42e585c50cee235c163801d1fc70a8411f48d7873609e437e87010df62a8c1d28aa90c1a265c83782608fbf09e437d870115461bf4554860d132e286c46b87df0015047613c86fb0e022a8c37e8aa90c1a265c50d88d70fbe04740054fb98cb63f8a576c2790df61c0455186fd155218344cb839b074a09841d082eb14bf0ce41664a2d8b520e9c1d283a1007628b410a411d8dfe1bec5538317061e229408e803e9477008c0054a098e021bfc2e582090bf127660368fb891af09e437d86fd15521c0455183a50736235c83f494d808a011c30048d791ae40742ed82790dfe1bec55386fd15521c0455186f30b4a0e9c1d08077001a41d457681410c1a22944cb851d062e0244356884b0f2a0ac425480ed0e161c5a46bc6fb0dfa2aa43808aa3211641dc37f86fb154e0e9c1d080290b4a422c0a088a5062e14740c4901d074a09e483d894d042a172c37e8aa90e022a8c158802d14be17cc30689970136235c1a189d914121cac32d8111176d27661cd83a504f2098480e85db0df61f7c37f8aa70de60e8417586570d5a16ec3c68231046a1c144ec8a3b0e9e0d6c1c4508b874a09e437d86fd15521c04551839b20ff09a4846507b80521bec2d485a5074e0e941d0907b020a41fa83dc6fb00521bf45548701154616941d383a102822294015907790960244846501d84f21bfc37d8aa70e022a8c1d2839b211e09a480e894d0bbe41dc82d800d0122297c590802f109541de37f86fb154e1c04551901d129a177c13c8bd7211e286c3ef800b00462fe40f480171641407613c908f14360e6c1d282690df61f7c549c3a1043e085c00c8a2f801a002a13cc6fb0dfa2aa43808aa3211a41a413c42db865a08a213cc6fb0dfa2aa43688a2f035a09e412c86ff0df62a9c3808aa305b625342ef8c7b1fba17e42e29076945f1bfc37d8aa70e022a8c16d894d0bbe09e400886fd155228240dc865b0b8216fc63d42db832a1bec37f8aa70dfa2aa43808aa30de60b6c52f851b0bba18344cb819f1412196c19f83110d5a2a4c3c5472b8dfe1bf433b42db8df61bf45548701154641ec37d872b00aa229437f8aa70dfa2aa432d82da8e5709e400886fb0fbe1bfc55386fd155216a41d383a50e56196c504819f00ca029c005801d02051cae13c801100ee065437f86fb154e1bf455485a90b4a0e9c1d283a1203a212c08180632116235c05585510686067c50483110e560444517472b830e1caa845c2790df61bf4554870115460254846501d84f2004406d901d033e410280ec6fb0b4a0e9c1d08a09145e0b6e37f86fb154e0c4437e8aa9067e09e400881950a3a019416d8a938e061d1c16c42db8dfe1bec55383110fbe1bcc3c586ad0bb6406c0054279832a1bfc37d8aa70dfa2aa43808aa30b5216942cf83a7074a0e841cd82790bb617742ef8a5f129a2a4c425908b0316423c132819f14120cfc0b788d705b6103410e81410bae22947d481110c862eca16dc31100520154452851d022204ec16d901d0e393ea63028fa8a03716a42d283a50742010480d5093804e0872847c6fb0e022a8c37e908d1551422e37d86ff154e1c0455182790bbe253437e8aa90cb641ee8478a08952716a41d383a500a6041213cca930df61bf455486d121161c042df86ff0bf2171437d8aa7129a0c543008fdd032a1bec37e8aa90736167c1d3816f11ae0d0c0c385a50742424c4258279005241ea13cc7010df62a8c25482af0de60e941c981f90e721c14388874f0f0203ac1c48649015e09e41509000a1271c0437d8aa3055e1bfc55386f30b520e9c1d28105005201440fc88a50e76147438390918f221ab2549c6fb1526282437e8aa90e022a8c847c19f211b18344cb4fdd8b7e1c0437f85cb040217e2549c6ff0dfa0b4484585bf0cee1bec37e8aa90dfe2a9c188833f0cb6065437982d90e8e1c0c3c586ad0a323f74549508b8df61bf4554906921131b4463d50878a2e1ab283fc84b20f700ac5175079803e002a83bcc7f184a1bec1d2839305362ff413889d8a0eb1bfc37d8aa70dfa2aa41d0839b0cae)) (q (ReplayFast.packedGroup 6 0xe6c1d2825f2179037e06f80e51079037e06f80e5074a0e6c518811c81bf03942d4859f08b61c0437d86fd15d21b4407080df023a003c37d870101ca1fac2d483a7074a0e6c3ef8265023e01ec4298101007a059e036800a823f03948348b5e823716a42cf83a5073601c403980e784ca115c85e40df832a037c38187470dfa1bec3808ae906861bfc573811b01ce284432d831105b1046e070800f01ca1c0437d87eb0b520e9c1d2801700b6413408040e781c2003c0ca80df0e061d0437d870101ca1fac0cf81ff136a046c00a87df2116039c005411b8dfa1bec3808ae9068603942d483a7074a0404429807905562ce41298b2f044242d2073c0e50b52167c037845681c701bc00540e18e021bec06f870301c6038456340e38df61c042d483a5074e039408288530e521bf45748551030e167c071816700f6116c84540e38e021bec2d283a70742044c0a088a881c316942cf906909e1037e37d8701030e039437f8ae70de616a42d2859f074e0e9438e878b01be22a428e8317027204dc0148113020a2b1c429802d14fa103c27886570bb61ab206fc78b01ca1bec37f870115ce1bcc2d483a7074a038c569851701be214c08290b3009e01444b38601062a2d5c07086aa81bf1bec37f870115ce038c56980df062a046c4b340df8df61c0406f8a1101c62b4c3a681870dfa1bec3808ae906861bcc3c586ff15ce145c07383890ee616941d383a10736050408f800f20e60bac32b86ac823f41b437d87010fd6002c37d86ff0e022b9c28b86fd15d215440c380e50de6047c489856b0946163a08fc7010df6046401f8359029e294a08dc3a7074216940a0906d0df61bfc3808ae70a2e1dcc37e8ae90aa2061c3f586f300aa012453e84a70b1e15942b58adf1226054400540e781ca1c0437d87eb0b4a0e9c1d082ad05560a9c4b389b513f61d24117814100922602071c6fb0e021d3437e8ae90686061c37f8ae70de6046c090811f122600fc187836107121bec38080df14221cc40c380e50b5216941d383a5074205040718853020202bc0b840e381ca1c0437d87eb055a0aac1538967136a27ec0248749045e002a06fc74d0e621c7437e86fb0e022ba41a1818701ca1bfc57386f30b520e9c1d283111f7222a407385830a2e2b4c08d8121122600fc1b0838902f202bc080885301c61c0437d837f01be05e408d891281c71bec38086ff15ce039c28d8a7d0a2e2b4c2c1871d1f7222a4188874d0e621bf45748343030e0394379811b0242244c01f8361071205e415680e312ce015457d40e78df61c0437f8ae70e3a3ee445483110dfa2ba432d82d10f161c3c0c380e50fd61bcc2d283a707421ab40a0906d005241cc00581732166214c84c8b5f01ce03b284cc0e50947128c856908a81cf00a407287010df60e941cd8393055a0aac1538967136a27ec02a822f14fa097c253909901ce02bc14c50b3809e01443894173874e1bec38086ff15ce1c747dc88a906221bf4574865b0de61e2c354874d0e620d0c0c380e50b520e940708ad302360484489803f06c205c41c480af01be42ca070c7730e621bf437d870115d215440c380e50dfe2b9c37985a9074e0e94342803f0232244c2b5858f02e602bc07090b38202214a839c04b00921c4a7dcc311030e147408881368c7b18f45db47218dfe1bec2ea901c83eb07d439087850e7528960c49072914b1bfc37d869c8e9f0e2409c874f0f1e1c7a382c5a9074e0e94064810281cb019407286fb0e021fac0058011216622a437e8ae90dfe2b9c2d2859f07420e6c7dc90c120d2195c07286fb0dfe1c0457390b311520c5c28e86fd0de616942cf83a507420034452821f0bb616f4356867504f21e3427487050e9e289485d86fb0dfe1c0457390b311520c5c0c486fd15d21bcc16381c914a627ec19e835b07120a9c1528853012226d2452c00d21661c0437f85a90b4a229482d84070b9216f42fc50c1a0d2019407290b30e021bec3f586ff0dfa0e941d086770b7a002c006905b043e2292852d0a518ad42fe2748678a177039438086fb0fd642ec82f50bd8fbe047285dc6fb0e0242cc45486fd15d21bfc57385a90b4a167c1d283a1073600440068215114a416c20385c90bf216f47dcc4f105d62b1c7dc8a10a173121c31d50b58e021bec1d28393015e09bc14c89fa81cb039400e85a9074e0e9400b810281cb005c0724abb8e021bec2d490290c75039607286fb0e02214c85988a9004a42d453e802d003a2aec46b903b8e021bfc37d83a5074217142fb85b10b7e40ec31b4abb95fe2c5c38086fb0b52165c2498b2508d62aea85ac025210316942d48406a0571c0437d83a50726072c14c82a1093b181431a40e58df61c044298005000242cc454818900ee259c01582ad002e229484087050e2203b4072849d015e2aec81590b4a10300ac37d86ff0e022b9c18b851d0312420285bc5bf0bed42d637d87010b520e941d3810310a61694253840714f942ce83690b28e971c2c3a550b3a15e1c0437d87eb20bd42c61398bfaa15f16941d383a1001a050280fd01f02c942b62d4859f00e6114a855c7930ef61c8a853c3eb188613dc61b4fa3a14e42a41f58fa317f142a65f58c0d04e23152853cc07187a09c45f350a5964e0fb462050a380de41e2576c5e115d9428638086fb0ba20a5431b507b98a2) (ReplayFast.packedGroup 6 0x44637e86fb0dfe2bac32b80e120da22ac18b80310bb61bcc28e86ad0f1a1e3c388818901be0e9c2d2859f073605bc471811110aa0ac425482ab0ad602bc01080e901d601ec0168aa9208a2a0a2b5c0df0df61bf4070811110aa0ac437986ff15d6195c83688ab062e00c42ed851d0d5a1e343c787810952192430d85a90b2e0e941c980250046124c1508aa285b3188450042ab802e0382088c3a70b520e9408280150201038601885db0cae1bf437d86ff15d61bcc1d3859f07360aac014870f02de238c0c380e111560c5c28e856a81c31bf437d839b0b3e0e9c387816f11c6061c01882ab01c20b6401485db02221bfc57587ed0b520e94028805510aa25b433a831500161cac03c807b13722aa481c80751f8a097a395c0df09520ac42d4859f074a0e6c07687150ef61cf40fc819504d2116c85e470f80620aac07082d90222282401485db0dfa1bec37f8aeb0fda037c37983a5072601dc38788ab00a2015442a896d03160ac4254831501da1c54005877b00ce018c39e8787053207dc324900314011c3e37e86fb0dfe2bac28e8317055600a40c486570062176c38740e185b2044401882ab1412176c32b86fd0df61bfc57580df0e021bcc2d48597074a0e4c54185f7094a146c2e485c501c21cac4558059062e03bc356849305421e345608a010f1e188415487810c911cae37e86fb0fda01944c040e1873600c415587010dfe180410981110dfa19dc16c86fb0fda0e9c2cf816f11c603844558981009e215450e86fd0df616a42cf89b900f242f459a8457048e01d459f40e180620aac38086ff0c02084c37e86fb05b21fb41d385a90b3e0e9409a80590202002c036806f08a6038216cc2ab005200c42ed81110cae1bf437d86ff15d61fb406f87010de60e9c2cf839b001a1cac0b788e3030e0b645418601094a146c02480451156215418b82b10d5a1e343c7871101da01e450e89b885b31bf437d839b0b3e0e9c006816f11c6061c00780290062176c32b86ff15d6037c37983a50096011c4558855062e147415884a90d5a1e343c7871101da01e413489b8855700c408886fd0dfe0e9c2d485a50b3e0e941d081410556101c0b982d90e16004410a8303174219d2385c6fd0df61fb482f42ab8dfe0e8401881110e020e9430085f70b963f1410a408b8116002a018c6fd0df61bfc57587ed01be0e9c2d2859f07420e6c018816f00ca0aac385814111561cec54185dd164200b442a808f00151cee37e86fb074e0aac1cd859f006205bc03287ed0e3b416c005470b85560e6c2cf83a7006205bc03286fd0df61fb451742ab802e1c2a018c2ab002e00c2155c6fb0dfa0aac018470b8df61bf4155d06d11561bf437d83a70b5216941d2840f154e2a0c42a88d70042040a018c6fb0dfa0aac50986ff15d61fb406f83a70b5216941d283a10e16050420788ab15062a9c2ee88d710aa2c840b981030062018c4b6821f034a002a385c6fb0dfa238c0c386ff15d6037c2d485a500521c2c18b851d0e3a17742ef8a8312da1014029817310aa01dc15884a921051c7637e86fb0dfe2bac385851d062e00a438e88e28e6f112c22d8aa88e1700a437e86fb11c6061c32b86ff15d6037c37985a90b4a22ac39b840500a201540b9885512da01dc15884a90bbe0c54076870b0e2a142c3bd8ad90f26421a39bc6fb0dfa00a41558a1311c6195c37f8aeb0fda037c37985a90b3e2a0c2ee851b0e6e25b415783150d5a1e443c2873b03f228744dc87df04a22aa45ab845100d224ca39bc6fb0dfa22ac50987ed0092013c00588550dfa1bec032807116ae1d2403c89b88e171bf437d85a50b3e13a43858aca8e530c5418b896d00aa22aa38ec1870cae1c3e379856b8d5a1e4c3bd872302710aae08886ff0dfa0b4433b41118dfa1bec3f685c10b7a0aac394870f0ce6284c38e89b9143615ac471907f0dfa1bec37f8aeb01be16a42d2906d115604445d885dd0bbe2a0c4b68041081d15ae39486fd0df61fb404a856b10a91c7637d86fd0e1e19cc50985c10b7a0aac39486ff15d61fb42d485a5074a0e8439b80650016006c00c8405042e1c7239bc6fd0df61bfc57585a90b4a0e941d0821f081e1c764b687130e6d1c3e2e085bd05561ca438e870e8e6f065c5eb45518dfa1bec06f860f15510aae15585508e531bf437d86ff15d6037c1d283a120b642bc0068a831156087c425471d804a1bf437d85bd0b5216942028a83002e235a387c5c10dfa1bfc2de86fb15d61fb406f85a90b4a41fc00589b90e1e101454185dd17ae09441238b5700ce3072387c70f0dfa1bec3f6909a8e1f16f437e86fb0dfe2bac06f85a90b4a167c2748acb0e1617742ef8a8312da10142078041009a1bf437d87ed20be05ca385cbb11876136463647038b7a160e2e385ba8ad7002c012801701be1bf437d85a90b4a0e941d0821f081a25b45768a828acb091c5eb417382e6154641e90bc894f142c09644a389aa19d21bfc189062e147409b90ab0d590d662e4840e85b31c0437f835882e70aac08d83ab02e60b6400543598b9217e216cc1ab0e550ab60bd82a085570e941cd85c104d10a9e1d58fac84a71c2c39b41bf81be1bfc37d8a570bbe24da0bcc64301bd05ce1d2839b04d105c62e7863481cb06fc5fc40df8e021bec2cf83a70736039406f816f11c1047e007800a81c3))) (q (q (ReplayFast.packedGroup 6 0x44400a80ed00da00c437e86fb0fda2edc005800f0795022e01886fd0df60e9c2d2859f073613c4234808a822300c437e86fb0dfe2bac1d385a90b4a167c1d2839b08d2041442a818b20fa22ac18b851d02221e3c38f813709e2022e0b7808a82231bec37e85a9074a0e9c234810510aa037c25482b1031600f405785a50b3e1c4407582ab005a00ac541896d08b6101c55490bd004242540d0813881db00f400e80ed02221c2a234c6fb0dfa044401e87ed1f81044600680110221046e63b827117f103b61d2839b107a099485e40e78b52167c1d2839b01cd0306144823e81172b2c08988e2807b00f4045803107962e4a045c03d011603b40608401022300c437e86fb074e16942cf83a107360bac0a083cb09e2284c4558111176d0306076803d00621bf437d86ff15d6037c2d2859f074a0e841cd82eb0236284c2ef896d043e085c02a80c109e222ac088c115159503b60768110823700c463d8bd70dfa1bec1d0839b0ad5044606f86fd0df62a0c25286ff15d6146c04583bb0bba0fe43af877b0f2600f401886f307420e6c17583cb1256284a076c6fd0df62a0c1d385a9074a00a4081885501ba03b201ec195011600c437e86fb0dfe2bac06f8701074e16a41d2803d10aa040c0888a830bba280c23485c9216d044601886fd0df61bfc57580df0802014c234896d0bbe31ea01ec6fd0df60444007849d007a046a234c6fd0df61bfc57580310b4a167c2788acb0c7a136c2348c3718761a9c62186ad8ba63f2a31ecbb7174a18f426b85d31f962eba088c03d0dfa1bec3f681110b13004482f449d807a1c2a076c6fb0dfa0e9c1d085a5028222ac01886ff15d6037c01680ed164e11a458141118df61bf41d383a10b4a050445580310b3e0e6c0b785890222238a16cc5c50bf1022e16c86fb0dfa16a41d283a70116040c42a859f073605bc24e88e28b132cc458180dd16c90b66045803d0dfa1bec3f682d920bd03b628e84a90562062c2ee802d01da0fec2c3c7170eae1d8224ec6fb0dfa0e9c1d085a5028222ac01885a90b3e101c2788a83159600b40898b0285b300c437e86fb0b521694008840707964294541408b8dfa1bec37f8aeb01be00a404585dd0bbe2a0c4b682d900aa014c455885503120c5c28e84a921061bec37e80df0dfe2bac04585dd1506177c4b6804d007a04e603b86fd0df6046e3f6811b0015030601886fd0df61bfc57587210c79022e37e86fb0dfe2bac09c872902720b6438785870df61bf40458855031600a4060877b0e2a03ac076849d0f121d5c39f87830f0a1e4437f8aeb0de616244b68055042622ac28e83cb0d59127603b80df0dfa1bec37985a90b3e192424e87371859162603b86fd0df616a42cf83a5073607e40ca845b04d22aa403e89b881831bec37e808b10aa04e4387858705b200a437f8aeb01be1bcc39e87870c92186c06081bd041225b42a8c31503ed022e09c803d0dfa1bec3f683a70b520e940238101011615444cb89b881171bf437d87ed0115161e01480310dfa1bec37f8aeb01be0e9c2d485a50b3e0e942c485870952128442a8aa90202014c0288099012e01dc4b688ab1372238c18a8341144a044608981108e1f04e42f5c5a90b4a10122b5cbb105d60b5c50942d981be1bf437d82af056225b40298854827300a401886fd0df61bfc57580df0de62a0c252851b027222ac16c8c7b171a31445d8846907f61d7c3bd8787093a19247cf82b112da013c42a449d8dfa1bec2d485970c3611ac2498ac088d300c437e86fb0b4a167c26f811085b31bec37e813911561bfc5758a830a36037c25280310e021bcc1d0839b0c020824109804f05d6215450982b10622030430d86490f061e141e59090818316a42cb83a50726030209cc6fd0df61bfc5758a830a3600a438086f303120c5c09c87230ef61e4c35682d90c02084c1e5c0310dfa1bec37f8aeb0b4a167c1d0839b05d613c4509865d15950b6637e86fb0dfe2bac37983171506146c014818902721c8c3bd87930d5619fc06f84a50e4a1d5c3b083f90efa1fb42d485a50b2e2e3416c858f08d213e45608ad9091a124c28a80730a86180c499843685b3037c37e86fb1506129401486ff15d6146c0c4831702721c943ab876107f61bcc391877b0f261ab401885a50b3e1374088403d802e00f2088c4f11595030624982a1022100f601282d90df61bf42d483a5074e040c42a803d0e021bfc2cb83930c020304249811103960a82088c6fd0df62b0406f8a010c42044216cc6fb0dfa00f446b8a8281831c0437f903b0c0100f601e83cb002e420201ec6fb0dfa030442a87010b5216941d28393158200f400b80250046103408882a120a6171424e41118dfa1bec5608701140218ec05a8b8e81c31e1c3bd871481830e9c2d483a51fb500f637e86fb01be0e941c9861b0c42280401182a080631bf437d86ff15d6037c37986570062176c070906d1156062418b851d0d5a1e343c787110f02044403b80c1007a215415884a90c9203b430d802d00562a0c4b685eb0ad62b0481582d88ad716a42cb83cb092500f638086ff074e16a41d28103007a00ec30040c1822201dc37e86fb0dfe2bac32b80e120da22ac18b80310bb61bcc28e86ad0f1a1e3c3c087110312037c05782ab10aa03040618a0115820aa424d86210c910aae15884a901d1) (ReplayFast.packedGroup 6 0x39c2db87010dfe16a42cb83a507260a6c31e85c70ba63074606848b08c623542f58951138118f661180e718521b7c06f863d0b92270e3218c1c8c7b0e941c9829b0c7925e607383a507420e6c1c985d117c225e41358633003a05ec0698fc7113d25e62e78c0d0b8a307438086fb0c7611741e088e187d6301a454c0e7074e167c1cd88e0913f16dc073800b074e16941d0812b00860502421c8a910862e14632889f0b961754630898d18d525c619682ce913f22a463280e70b6e1c0437f83a507260a6c5f7827112e2171c2e98c6111aa17ac44f8917123e17744904971915231945f78271074a0e4c14d80e70b6e1bfc37d8c6b0dbe037c4ff863d0b9225e4630463d8b52165c31e48439152039c2d48597074a0e4c42185c70baa174c14d848b130225c24dcc6fd0df6279c4f289b58d7e107a4a8c9b50c3e254455b85e314c524ee4a889530bba24ea4b5c6ff0df61c4c4b54971874a0e4c14d8701171e2e345b78b7d2006118c455c64313c1210e45489711156210c4dc89c303ae271e4c182ce938b1b7c31549c39086039c4c0403f8dfe1bec01f49c18e021bfc4f189e10bba271a4dcc0e704d626024dac6ff0df61c4c55f49979562187c55648ab915225c407385a90b2e0e941c9829b1156172431ec48b130100fe31e803f0d061a044e0403f8df61bfc31e803f0d0a27ba4c0c01d02f603624bcc5df11aa248a455c8a9074a0e4c14d89790bb200844c088ab13070cb4115497991521764010811b12f2260c4c6c6df02f1260e2db80e700160e941c9829b130222ac19682290fbe091c0088bd8930314cc3a0897692f332041388c0092ef039c06c815311f125c61d2839310622e3c5cb829f0dbe037c4bb900316de172c4b8497781be1bec4f3846316fa17244b8c643171924de2ee8958915322a4319826b0e2e24dc115496d83563fb24b3cacd0d822b3a49bc32d11f3039c2db83a70b3e0e6c00e817b0016238406948a98b9e1c5c2e685d10b8a1c0437d863b08ba22a46358c4911f20f142db84f309ee134c62f48f998d62fbc29988f9113e24ae1e281c50d0e1b3244fcc6101ce16dc7e981ed113e2c6a47cc0e70b6e0e9c2cf839b065a00740bd808b0016238682b815691531c0437d863b08ba173c38b85d10b8a039c2db88e111aa22a420c82290bd623e2489c4f3078923e638086ff0dfa184430788e395ca25942f18a7a915322a411448e1883e1b1636286c3006122ae073817b02bd22a612085af0496091c5ab8bd7107f00440db474d801a3fb23a0c45d083d1c5637e811d14721afc51b40e7874a1d04057839300e220fc14f80e70e2a1c042d4859f00ca01cc5a7883118ca09cc3a684572002092c429c9770c3a25c2425c9e50d82271241fc741015e01c4039871681cf1d0405780710e2a1bf437d83a50726104441f8717053e0194073874d10a6212c3ef827310ab279c4f286bf13bd212e37d88551339039e3a080af074a01941c9807108221c5c14f883f0e2a1bf40aa874d01ce214c42a87df109609cc4e2484b8446212a42ac5a90822167c22b8701131a26644b8861f0f15214e03285a90822167c22b83a50e8202bc1c980710e2e0a7c38a846710a61e2c3ef826f12dd214e233846517f6175c62a484b8d822792421c5a90b2e17442eb848a907f01c4208806b106120de3068a38906316a42cb871709211d06035874100e62e123f5c3eb07691d0603587408fbf092c5ad478d83fe06da3c5c44516b51e0e4c186c113591d0603887150e9a0e94208871707260a7c5c78065082216a42cf874108ae2cbc138824b088a25ba3a6c06500e20e941cd82648e93188c31080de8e8f20c442180b7102d1d062d4859f08ae165c5978b8516de17442eb844509222e3c5be84630e551cfe39f881d016e20da39fc0b3016a23e239ec0df0c4227d239dc6d100611cde54e8a990c1a263a395c11d0e021bf454387238c3a26343068a8a8e2f16d42d485970e2d1c562da85a90b2e1c8c03480630e2a1c5e38785cf09191c56391806316ea01a46098717183a301c38086fb0b5216942cb83a50726308c248829f08ce1c54606840507d61ca64e38a670c3e298a38ac3a500c60e4c14f83a10736175c2e98be10e2a30a2391c717180e16a42cf83a507362cfc0398c1308a6110c08e82650e46173c2e9872598461b7c6144723983a301c38086fd0b521694606840507d629744c3860d14b11c7e482883e8e2f301c37d85a90b2e0e941d0839b072617142e485cb0b8e0a6c6118c0d17c230a438a8b3f0e2e304c0378b750926400c23587108e2f1c042d4859f0b2e104423184430916114c543811d0c3e273a38acc230df616a42cb806900c6304c2488b752006119c388c6df13cd1c3e38086fb074a0e4c31d86350ba20a62030c70113ee1bf44fe83a507361834134897880bf0184000805e8e170d4c09b4671857a0402324c57b0a2918f64e18fd713d9102e0e086270bbe1a2a204c4090b46102a2b5c3570db512962559034893b12cc2aa85ac88d31be432443cb8976040209cc6710aba1b6209bc18f02dd045e116903c82230af413240ed8a4215e425685ac81170074068403d80d210ca018c39b0742167c2d283a70df61bf43f68031007a03b40368111011622ac2788469026e2b2c0b788e3022e284c175800f1301022e0458137807a)) (q (ReplayFast.packedGroup 6 0x165c2d4840b015e124c38086fb13ba27ac4f7861d038e2fea471c8e304de09dc61148e3a1622f8a072c2af081616942cb85150b8a25e407282ed1262238c49b893d128f09bc0e3493d97d613dc5fb4937983213dc60648e3925a238a498c0e70b6e0e941d0821710860872471c40b17f2238c0e3492d8dfe24dc52b40e592f217141d28393081602bc14c803f059625444718925128e0392471cc1d04de2fe2157c40b015e039c2da83a507260abc50b484188ce11ac62442af855e16d407385b7074e167c1cd85c5146a41bc420823d059a09640d5800b02de048c0ab48418b5e0e941d0822d058e06ec0da800f04390abe07385b5055e0cf619c823c855f0e941d0840b015e0e4c51a82a10b8a085c319861b04d616942cb851501ce16dc2da86ff0dfa167c11682cf05da25e45408545086a24c4157833d10822fac6288bcb0e2607ac340892d0d8225a2420c3a50742085c37f83bd09ee31b45fb8bd511c607ac2ee8952867b0e941d08217126e071c5fc42af874a0e8410b86ff055e210427b8beb18a20cf45e54841874a0e8410b86ff18da2fdc5ea833d8e2607ac51142af8e021bfc37e86fb14c229d45378a7314e224f451988410936177c18a82af06be0cf40c587509503039c2db859f073605740af81230016294e04d813692af315427b8c6e926f1bfc4ab8ff1126d25662328c64928f1bfc38986830d0e2562072c6ff0df6294c38980e5128d294e341868714e123560248130881723542ea85d10b96102c5c78b8d131a2e5a205c8d50bae172c20580e70b6a0a2400f85eb04760c0c5294a7d812209a252bc95714e2177c49e4a538b6e0e8416581d9143a40c247cc3b91879075e11f81d7059d235620588d50b9e039c2da83a507260ce47f185b701ce008400585b5067208fc47c83d3019e04b44f6815692c71bfc37d80df15c6177c4b14a4b8dfe1bec36f868515c528a638086fd01be2b743608a4a91ab102c46a8a290672047a524c6d10d95291e37f86fb1fa91ca638086fb0e51259e37e86fb12ce1b1452486bf148d28d607385b514291b3636f86cc945328a42ec83391469290623183c4947331ac36f90bc946f11741e24a35803a28d42db80e7001616d41d2839b047a0b340d58268946b16dc073800b074a0e840068011042a3f7a518c3e503c61802514c0e70b6a0a3c50a48d58816039c2da83a5072623542e68a1692cf1bf437d89671481288e340894291ab2e5c5be8b6f0816039c2da83a50726235450bc2a1142b0ce411f48d58dfe17144bc8b8d11aa28540e282ed059625443898683128528561f58b78942708fc508c2cf04d63f1a4f6d0af074e167c1cd816e92bb1c0437f8a7715b6178c4ae491f8e021bfc48f4997803a27b24bbc7010df6265c4ee496b8e021bfc5688683144525667f8895892af1c044ab494d8b6e039c00585af0dfe1bf42d2859f07420e6c16581d9034a2842493c4e90ce91a6618181328c7b1174135863a88170e941c9863d124e102c5ba86990bae0a6c4bb46998dfe1bec1d28393129a175414d86991fa9238e38987010dfe227c360892d149e178c51a489f8e021bfc37e88e28d331a6444f494d984630a436f80df129a172c4e1494d984630a436f8c0d074a0e4c14d85d912d6227c17689fb129a306427b868e929b16dc2698421129925ae279889f12570bb4347440b88160c0c495495792ae3fc4537492b881617542eb863d01ce16dc495801f0016284c4f647138dfe1bec06f871312d617845404a13874e16942cf8597073614542a1817b02560564857816e942313a433a82ea9257102c2ea85d7124e18f407385b70b6a1bec2d485a50b2e0e941c98b8f053e2e5c2498b7d0dbe10e42a18b890a2a13dc01f87491561102e493863d074a0e4c14d892b0b92174c4bb8b8f171a2dbc5cb8a1104e21b7c176840a92ef039c2db85b508fe00844bb84389423174c2e486ff0df62e3c5c68b6f172e09c436f803f01be27fc1e685dd139924ae493892b14220c1c509491d8e021bfc48e4a13874a0e4c14d889e9397177c2f089ca93ef0f14628491f93ee247c2f189c894232e3c5b782710b8e2e3446a81c292570e941c98927053618f407385b7074e16a42d28597142205ec00e808b0016284c28a892b0259284e2a190589423039c2db85b50df616a42d28597171e2dbc5cb849316fa09c436f84390a862e2428a84f713dd280e2db854309a5227e073817b003a227c04549ed82f604ca4adc6ff0df6037c56b85df12b524764f6891d0bbe27aa08fc307059d010610b821d0082047a4fec303059d253607385b70b6a1c0437f83a70b520e9421a801d01aa002c049894d020927ee06f8031139f182c08e49278b9e173431e80e70b6e16d42d28597124e120c21c854311f214540a980e70b6e0e9c2d483a5003a04b400580d3125742bc0218104924b1c0437f8925145228542ef8a1692532f740078b28924f17442e285b5171a2dbc387845d124e0bb446a81c4924f173c5be85cd172e17445b785c5171a1bfc37e82cb059e0cb446a895112f225ac492868312d21afc49549258e021bfc49389290bba24924bcc5cf0b8a17aa4a8c5d10b8a039c2db83a50742085c10e81a51fd9235607385b703d607b45b58aff1087003c7f6463d90862dd44bc8c230c7a172c2ea8c1d131a30a231ecc231826) (q (ReplayFast.packedGroup 6 0x16bc37f86fd0b52165c1d283a107360f2402085cb0bae17540e981cd03a22544249800b0596069410f800d05d619d426a80e5107a10d442081150e520f34139892306fd0f3660688e118390456632878b11f10396030804103a241ba020c06101ce16dc1d283a1008217244a640418792039420580af01ce16dc2da85a90b2e124c4f0840b07920f3447185970b5202bc2498393074a0a84072806101ce16dc2da83a1137e04542ed804113810f3620580af01ce16d44bb83c980c217142e8893080c301844a883a50c660e4c20580af0ba20a7c2eb85970b52124c2ea85cb0df60f2448f8c7712ae1c4463e43c980c217442e5863308160f2460e827318ed0f264bc806180c218cc1d28393081602bc14c83c90b9e17242e988e317f231f47e38a328793018431980e5081602bc07385b70b6a16a42cb83c9092626fc08ac5970b52102c05784930df60e941c9829911c621044f386fd13ca295c2e3811506ff26e463541158b2e16a420580af09261bfc4f180e50de6248c4f783cd13ba0b1c09088551f5e26ec44e84cb06fe04544ed43cd8dfa1bec42589e6879303940308633074a0e4c20580af05321c0437d85c50c761c5c22e8a0309e627da0b9c2ed12e1018603085db074a0e4c319840b015e0a6407385b70b6a05cc2e785d311c6320448f83d10792002c48c905b08ce31ac41e843482e703941d283930c66102c057829901ce16dc2da85a90b2e05cc24988e313c224620b9c0610bb60e941c98633081602bc14c85cd18523004137894e80c319fc2ed83a5072618cc20580af0532039407385b70b6a1bfc2d485a50b3e20c438788e30bb2247c1e883cd00162474267905b081e003c27881730d020182418c3a5072618cc20580af053220c449285cf0792238c48f492581ca039c2db85b50b3e0e6c5018543086e2494093812902b2002c04e8136924b03942ed85eb0e26039c2db85b50a8610dc492868314e224cc46b4a718dfe1bf453f86bf14f129961d385a9074a040c0068100946b190c62a46338c66175c2cb85a9081602bc2e884930baa172c4a88a3518fa3164640846b127528d631985d7081617442e58a6518ee255c36f8a3504d618aa532c63312f303944a885d70b2e16a420580af0ba2124c07385b70b6a278449d49518bae172c2f54633881602bc1c983a5146a0a842e2895117f2173c5f5863301ca039c2db85b512f224ec23289bf17dd298e2ef894494c31a9c346493b8e0224ec53085e30bbe298a530c7010dfe2adc2f08a6494af102c42089b518c1291e23583c0946703944f5c50b007d278642089bf8a8610e2491c9bf0dfe1bec4f3868313c523ee1e28bea915314cc52443d383da0712072c3d301ca175c2e4893087a723ec454840b01ca175c2e789eb11c602bc1c983a50542174c2e480e70b6e16d42d4859f12460f4c63e891f07a224642338c6b086a002c82d845a92331c0437f891913c6177c4f043d39152102c07285d70b9e27ac47183d309e602bc1c983a5054200fc4ffc2ed1fd127be37f86fb13ce1a044f149238dfe1bec5fc8c010dbe037c4ff85df124523ee454840b01ca175c2e789eb11c602bc1c983a50542174c2e4845d0792247c4e28c7c915303942e7904887b3041c5d943d381ca175c1d285c901ce16dc1d0894d081603942eb85cf13d6238c0578393074a0a842e985c901ce16dc37d891d07a60f341ec891f17f231dc63e89ef14661b7c167800b024e22a447d4a33983a288e1968ffa93df174c2e48c7d0b9e31dc2eb840b015e0e4c1d282a10df61c4248ec40b015e175c1c983a50b9e0a842e985c90df627bc48e8c77143f1b7c63e49eb81ca173c07385b5081602bc2eb897787260e9450b494d842e0874455c00f03af006c00540e5881602bc2d28597074a0e4c07285cb0ba2175428a81d7053e2534421893712a609cc455846b18b200fc0e8894f8bd6247a455c40b01ca17442ea894d12a6075c49b82730b96210c1d28393015e0a7c2cb85a909261c04455494d881603942e88597015e16942ea8515074a0e4c0eb829f129e074c0e8894c929f165c2d4840b015e1744249894f0b96255c2f5892c92b30064005494f8baa17442e587010dfe1bec5568ab1155e25dc6408c770d06177c50f81d1129d23ee41c80b311f5255e628846b18ed254e4ab8c80927b02d405b881a83af039407385b50672075a48fc6ff123d24ee38086ff127524de49b8c28924324f4600484398a231f427b8c6c81cb102c07285cd0b8e254c471892109e624c44ac884317d611ac5fd48438b6e039c4f58c51038607b40f58b1710862f2a4f5c40b01ce16dc2358c770386257e0f681eb164a210c5ec49598816238c0578393074a0a842cb85a909261c0437f89e113c624642ef89f690ab165c2d4840b015e124c07385b70b6a1bf437d8439108221524a9c40b015e0e4c1d280e50b9a0a8451a4921948e0392420c84112b23152072c40b015e16a42cb83a50726039462c8c0112a60a644908493190211ac37e840b185209bc4f286fb13ce1b047fd492188163004614826f074a0e4c05782990dfe171463e89791262247e48f89cb1242177448b495381ca30044a8ca35127f09ac7e3906e855f257c2ee893e81cb16942cb8515081602bc1d28393055e0a6407288e3007e0bb44a889571fd224f24a8c03f05da) (ReplayFast.packedGroup 6 0x1ddc2c747718eea163a3a9c7730b1d1c663b8858e87131d4c1c441098e32042238dc71b0211256e38080410df618d20bac18502e905de0c2817681d7062c075470b81361c2a252c573094904e637e81388ad71bf42b54671832619c21e5c193079500f61d6803c822f0d1c08b42ab83160aaa4abc02520a125460208aba929f010484b494d8642411a4a1c749200d04160c9810481ff064c07f41038326040a080c193020110d61d684348ca71c0432946518e021942327c7010c9d133e1d784ce899b0ebc26646f98df23e7a1f0c3ab07c10f761d583dc87bf0eac1ef44d1875e1342218c3ad086110e61d68438828306440a04433875a10ca21bc3ad086d1af637f86bc8d771bfc35d46b98dfe1ae235bc6ff0d6d1bc637d86f08ddf1bec37746ed8df61bb236dc6fd0db51b6637e86d88daf1bf436b48a580822292499c075201924c60738c0c924b17447d447398f1e1ce23aac3890b1e408c3aa491982d6057242ac247033120c61c487570ea91f960bd80d28e8714cc425473d80c603bc05345ff83d6071224ac06b1301123e29b841e881709dc1398ed0854712542ca848e853b0a741c782a2879311041da427989aa0eda0e0cfdd00821c0437f85f9141209e2073c89d01cd05be279899681cf010437f80e70e0207042d885f90bee05bc1d7840b074a0e4c1e482a100e20ce41668237033e20c21e4c16f00821bfc07387010b6217e42fb83af074a0e840368339059a0074838800b034a08520e6c7990e8507060b783af01ce01042dd83390bfd05be1d3840b0b5216942cb8515038205bc1d680750c0e2494249894282df07040b7840b18aa316436f8c4d0df616a42cf8597091631242a289310a6e2df455a82890e79070620583a50726070403a8607142e21540e0c16f17d6102c62a8c590dbe16942cb8515189a1bec2d4859f091631242a289310a6e2b3c5be87e5156a292c0368749039a078c0e041cd81ce073408e81d3888230b20b7c3a70b4a165c28a81d30c0e16c40b783c91266118c48c41d3874e074a4a1c435087216a42cf80230016116c04f90af047a054c09641d3913a074a491c09f1475074e491840b07260e9415081d300ea2852491c92310ab16942cb8515075a01b419c88549247010449181d292830ce442541d38b3e165c2a2840b03a524ce63584f718bd246607382ad80823fca0e9c339055905be2cf85970a8a169428a840b12a6074a073c16f0816039c5f58721123124c662686fb0b3e165c6248545108214dc55a40c180da0302496c071142905be1d3816e9243107c299891309a505be490892d1262181c03a816f075e102c2d48597124a124c4df469980461a62498c0e717f22634600492d81ce24842d4840b0b2e122c44e86ff0df616a42d28bf918022fbc36f846301be2afc2ee840514cd24a629984d3875e134a492c04112470c0c48e49218816039c44e8bfa82f3008c099416f82f222740b7491d8512007c0f0489d860641ba1e4c59f0b2e15140e9c33912cd05be2d285970a2a039c1d283a117f2300449086df02de256c353821720d22ff20bcc5a50b2e145420587010dfa16a463b8953080a30f41f58a7314de182c1da416f8dfe1bf437d8ad515ae1b0419c8a4481cf1bfc02086fb02f21bfc37d804103a6039a091c3c50e92071a073c12300ea05bc2d880e7065a284a073c89d123a14cc20580e718ee1b3463e40e7837a05bc091807501ce102c1e484f30bd61c4c49186df07860fac621492380ea16cc2d883c5078611741f9843512662c921e4c1bd02de048c03a80e70b661c042f58713125a248c36f83c908d60ef430e8b97128200740f581ed1252002a491c7130b66102c37f8c810d02248c1de895f1285248e2058fe51879039e2d983a50742039c10b491d824601d40b785b3201a134c47cc45d12252276091807502de16cc2d881bd081616942cb83a50726145419c889c82471bfc02086fb024605e60e9840b1231048e37f86fb0082074c205816f0b6606f419c82cf059a0bb403881230a6605e220dc6070c650ab61d2839300e20ab20b7c16f074f010437f86fb03a505be20583a70c0e24640b78071075e06f419c8123059e0b3429982ed02f316a4205859709161c0437e88f902f231f463584630c86037c51e86c1157105e636f803101be05e4630907b0c16106a47ccc77038e071413581eb03da08dc5ec896d164923860308158874f05bc1d788e082df06f4205859f0b2e23e42dc86070a8a048e03883a70b3e0e941cd839306720b3c0af815d024605ec00582a1046e026c0b7491998aa31646288a350dbe037a47cc1bd11c200241d6840b0b3e165c1d283930a8a0ce4156c15f055a08fa470c0410b75227611f82a110ab05ec00e8157025a27b4005484b82f6419a41ec00d20bd20c61d283a1073608541348017009a417a38bc3eb0e23135c1db470f87d60eca205c0410df61c043028637051e3ea420585a90c6a165c2468075075a0ce43878543059e134c093815e8e1f2fdc0838b9a8c670eb42dd45ff87420e6c2df85bd05d60b32205c6fb00821c04302893f0c6d0f4602086ff0df63f1c34e43c99fca310a1bfc1eb0385074e183869c839b010438086ff0b5216942ff8933080d045613581c681cf08740d48fec81cb3edc611406193da04aa020c061081602bc07385b70b6a))))) (q (q (q (ReplayFast.packedGroup 6 0xe941cd906904c211444c94a4d984a440463f49ab8c86183430580e7008226ac5268c8115c640ee01283de95c701042d4859708ba124420a80210d7e40ec1f04a4d8c0a28cc4ad49ab81ce0eac020859f0b2e1ab42a2910301ce1ab41d580410dfe1bec63785370b7626ac5718235149944261d5804122052d1650e85dd0dfe1bf42d4859f12d22d14883c60f220b114455251038c0a16ea87fc1c317f93ff638086fb0832107422e86c51ffa18ea5a2c5db0c86186422084450dfa1bfc4db8c3d168a43fc6039101a19618f287fc3a50742096449282168c7b1c0437d82270c7a107a54dc19f04c128762ee85e107ca176c02086ff0dfa16a42cf90bd186611441d583f51636006c1f08a1d154a183c1d881990cc22f3c8348c68943b1bfc37e860d0da2182c4c98c69023a1afc54d8963143a19e287ecc5f020e2ea239ac01b16511c1e3838734a1f70c0c095496987ca1bfc37e889f0bc217744b450f985ae066a52ac1c90d39258e2cf8597099615124b0c1eb033124be17682d1059506fe49781bf0d8a258a49ac01b145d24be38086ff0dfa24bc36286bf14a229542ef8934925f1bf45148a4d0bbe2584360892e949b1bfc37e8ae10d82293287bc041074a0e4c14f829b003e077a87acc7707d63152879c0410e021bec1d2839305360a642418634a1e3010437f86fb16be1a6a1e6c3cd076943be0ff88d6a1db150c15350eb8b3e0e6c2a1813702b143a602087010df6439e23e8634a1cb0e941c98021004e0a82871cb5b0dbe2d82870c94f18f9437e13b81c2a1bb13545c44f9f89ae436c7cf83b6a1b7135c2644bb198da041c5d850d984e2070a86bc6c5045506ae0d582cca1ab01ac0bd80d0a1a712444ab4a65875616a41d281010206299403281d6a1a3011c08250cf80d6055c04780d0a19b18744fc50cb8d8a08a2864cc6d09ae31ea5d7c4d709be2eba863c51307c531d636f8c74a0070e941d0839b0726400c5b78be0a18b009c10a40d7824e035a861c84105592df6233846316f91dde156877696df09cc1388b6e8eef1ddc4dc497d8e021bec4be49c983fe2722860c155001542f66308c4907d630ca4bec99910a625f24e6c3a507420e6c1c98bd720320fac5e5499d874a0e841cd839316ae2d2c1f58b4293331d2438086fb1332187c4ce49c98032077248fc91f0e9224ea394c7010df61ca43a489c90c3a2732549c3a5152542ee1d5800a8e3b018c38e50b7863e1aea85ac2b7020220f408150b386a60992858c2b90ca542b601381e0a1570a7414f8027056a077a854c6430c2d4296233827318b12de65bb8b790b59426e15b8104a1331a94346509789ee0f1284ac30303b142460078bbaa11716cc00550878256420e292814098b331641134b6b89aa2daa840c26f205141f61258228a0e713cc838c4d5099d41b608180a69917322c6b3868583da0fcc34281c4a0b30b941665057875e417a828c3af2099411e1a682b3075141162e783dea07713cc34450399a56137c6c14b5596aa2d4c1d4503589ae199a818c6a70cc540a67e49028a05712d481b5029836e09041135023820e349a806c4d71c59401e22284411a8d400615f86529faf172c7eb4ff387e60f027f8c2ed03893f8e27b83c29fbf041c6ca4fdb895e0f7a7ebc20103b93f561fa83c89f97117427983dc9f8f0b941654fc5820e388a7dcc2e720ed3eb60088fb49f53137c7d94fa38496020a7cfc3e509e60f82489c913099d316620c860f0c5130362e483de97ef009c0108dbe97d7107c29984d317c713cc5204ba189aa3eca056c4d509a102a6056800301512e6e18f86b89713142c2674b6b8a6613424ddc24713751a161e186850bd12aa61378aa91ff52d962208b39883a14cc59c4b5f89e60f0a59cc4d1166313541dc4b2f88ba255a594c50b07c12c9e27984ce964b13cc4944b218b8a16ea58bc521099d2c0e26283b895ff0f941ef42078b96081c17d81de95f7041c7074aed88c61062575c4af0ca52ba632185e695cf05640c7816b0b592b7e2de85ba95b3041c6584ad780460772569c1071c412b460f48198959f09cc1134acd88c60efa563c4190c42185a560c44108312afe2fd85f706522aee29186b895630cb40ab4aaf83da070a556c3eb07852aa60b981c6954f0ee4262841c954709bc1134a8387e60f0a540c41908ba0f7c53ac3e5079129ce0ff81b294af16cc82f4a4b8d4e1992522c465083128f60358a3b82f6022a519c45d0831285e2b18a1586ae04da509c24713dd28260838e189407091c4df822893fb0b4416449f787da0f0a4f7c1f3033127b60f1819893c70f941da49e183c22776135822693b70f9422e83de93830c0c0f049bf865a27f24ddc199044e078c13581dc93031b3c320861292f3092c22286188b1300941d5858892ef041c705495f8756257a4b6c445083125ae1238967845224de0ce832d126d257e012905e926f0b44166479985a206723cbc46507891e3e0738fa28f0b010481443cd81ce0f323bec073137d1dee07389368ef325ac06f477781ce42a23bac04120551d5e15d87788d571bdc3554165830e05920b1c18702c51aa637b86a881d3062c074413b831204ea396c7570e591d9e3bd87668ebf1dec3af47658f0a1d9238dc78f0e351dae3c7876a8eb71e3c3ad41098f2e04223b7c7990edd163e3be858e8ee7) (ReplayFast.packedGroup 6 0x258c63a86df0c36010438086fd0b4a167c1d2839b0a66267464186d1135616fc62184e709ae267c56282610c3e039c7cf90e513d126ae63e86430c29267637f86fd0b4a167c2e08bdd033a0b4485f496381be182c01849398e021bfc48886df00621b4449c85bd0b7e31045ed819914620ed249dc3e50c0124e606f86430dfe1bf449385c118762f5c0ce83b905a2135433c492781be00c43219088922342a463e86190b7a243e3688c82921b005482848e3972e1b7c06f80310c861b445c685bd1725237e0398543086d237603a823c906f308c392873b01be16f44e1473b8e4a1cec612440d80ea08fa0d8c5b10b661df4339840d03611e1630788368ce7150c269440d8b621c042d48025003a008c07390f30f0906c620681b10ce623662a184d0881b16c42d982cb024e01cc2a190eb02b2002c04e8436836316cc2d2859f144206c4278800b085a13420e9c61b0b52167c20888d908c611440e9840c91b724c45e58247044d236630d8411077e16a42cb848b0c86176c32b87010dfe1bf455c8ab70cb6282c2f5893b034e170a3cecc810d5a31ba39ac4650781103638086fd146a1b4455043bf8e6a10340b285db0e021bfc2d485a50b3e114420283bf09e61e74620844114b2047452d86430d0231fc8308c828f3b16a42cf84510b4a176c20280e70f3a110441f8c0710a3432c11a43bf82ca16a42cf84510b4a176c202840d0e6a039c428879d088230b460383bf107f1c0437e883e877f08d420983be8f3b1c0437f86fd074a0e6c52c8a5d14b61fa432d85df130e1e7450248518786315a206c73501ce05942ed87010dfe1bf42d485a50b3e0e941cd840d10a2114460384050882296452d89870bbe098449c819f0ced21462ed85a90b4a1014206873501ce05942d4859f08a2301c22087e8881b05942ed87010dfa16a42d2859f081a114420287e9107f183c3088a7a8fd31c0437e8a590c1a2972394c60f1451103639a81650e5216a42cb9101091610345b28c3c8e531cd488081650b52165c2459049081b039c2ed85a90b4a089c13587e7081a1ca23f3c041074a0e6c135899904c209944e48fd916dd1e7654d89388e6b05943ce8c6b0bb61bfc37e873518d21b4435385eb14fd1cd60b28c490f3a31ac39a845d107e319438086fb0c761fa437f86fd0cea13543f380310c160ecc61947e784d631ac62487e701ce304c37f86fd0b52167c11582270d82441a41fc1650c861fa606f85e50fcf1a041e1479d98920594878478d98d219d43abc27918651cd60b287348ea71a041df473587823122397c01f13811c9e02089568e1b009c1f046e1820e404a36ac259107d1b4e4a78c6a8c7b238c5c7437d8082409a1a0c3411786092c59a4341848e094459f43118b52165c492828909210c3e007878c834301041d283a1034108d62208227083e18f43a48c3c83430f7c00d909282cb1bfc37e89ab01be068436086bf0da61b54368823502ca0c3c20e867518d10c3e38085a90b3e114454c80df00821bfc37d84d512c61a6c54a86810772310a0b2c0df0e021bfc2d4859f15b6293c54f814d02a6115c46e890f00ee0d942b781650eae1c9a11ac1a10da226ac06f86c10e021bfc308830f149e26c437f87010fce01041d2839b0b7608d413090690e690c3e4d581a101be0c3c2b6831101be26d461943118bb626ac0d080df061e1b8483a86d10dfe1bf42d2859f088242f463486ad124d0c3e0d083410a36127c36986f30ea60c3c805831086832bbc2208af086230f944d580df03421afc36986d506221b442ed80410dfe1bf41a083f5088242f46348b1b0cea006c4b183e08683037c02087010dfe1bf437d8c331882111433a816512c61a6c46c868120e90c4638088db02ca112c2228c32861f0684369851b0de6127c38c872f0e121b444d580df0d7e0c3c0d089ab01be1afc3808311028a0534486836502e90c460d086d11356037c35f86c10e021bfc37e8a2920ea1a0452189630cea28fc1d88c40861f1e4c3ce80df0082167c2cb867f0d520df418783110dd2186c1a08545075e1ab4073902686831c045148a27058e28320d0c9ab01be1c0437f86fd0de6167c2cb8ae50a3606842a28add0d8a159c52886130c2a127c2a3834111be051438689108683061c1a0807f203d1c360c283650e191d5e397817484a7094c2c741a18dfa1c044d587e9008206842dd473598d2110462041a19356176c1f2889f0eae1cd430280e70dfa1c043f480df008216a42cf8597074a0e844ce821d043e009c1ef849100da002c00881a108ae438c0828850933b181407386fd0e021fa406f80410b52167c2cb83a50736006c1ef849113b23ef4022800f04d2115c871885190a226cc03e8aa08e6b1bf438089ab0fd201042dd85db07ca227c2d4859f0c121cd446b8a1d08ae26745504a4d8876184a39ac3e500820e941d08735043a009c594473587ca010439a499d943a42f4222899c943b16a42cb800d1f7a415c4a8848d0ee91d5e37e87010fd2010437f86fb0b5216942cf85970d5a039c34d85bb0c121d5c52886c515ba258c3098ac5076242f446b8c2d088a3fd44ce8fbd16f11d5e37f80410df61a7435680e7074a0e841cd8721058e085c10e800f0376099482b8fbd0eae25424d5c3e50bba28745a289ab0bba190c30686d10c16293437f85a90b3e)) (q (ReplayFast.packedGroup 6 0x235e018861d136520de1e6839b074a039c13081af0b52165c24581d50b3e20dc4cc89430c221144395483781ce075402087010dfe1bec62c883712621a6c81984f3183a24ec566483f92e21b323c7cb2f083d1dee01381de879b06bc2df85c103aa0f3463086430ef61e266308c6918661c0437f86fd0b5216942cf8ae5113e1a9c2028c6b0d5a317c27384d715891dee0d785c10da231a21e6c5a9035e167c22885bf03aa0f342a4cc3b088204744e181af0b7e41ec20c43cd8b8206bc38086ff0dfa167c2cb8643079a110462081d30a922b9435390750d5a30dc2a2853715b9152622085c108bf1b4462043cd8c86037c2d481af0b3e11442df85c100821c0437f86fb0de616942f58a9f12920c542f18a59080a0f3457b877b151e14642a486df19061aa434d87931f362a1c2b6845f0e111dee620877989aa0eca1e6c7010dfe2a7c2d2859f0d4e1de432c84e70d5a0ecc62141d5835e16a42cf8c6503aa31dc1e685c108a230f463f84410da217aa3bcc7010dfe2a7c32c8a8e8bd71c0437f86fd1542252c2ef8aa4879b06bc6328c3d088216a42cf845103aa31dc38086ff0dfa2f642e18fb3076a13544b4867905a206740cd860d0bc62a7a19ec7e9130d07560d78c650e021bfc3008a75187906c61d283a1003643120d7c5b1035e17ac07341af8b620cf41e681d507360e9413085c10b7e068c2cf85a50362139c0d7826500821c0437d87530c6e16cc829905e8ea71c0437f86fd187a31fc63b84d70da22b1456485df12a90f66120861883ab07542d883d921d224c437d80410e0218d422e80e7036218dc87987210ef60f122f5d0e907b30cf41ec83cc83ab0f342d881d521d20cf41ec43d58bc206620eac33d0b62010438086fb03aa315431b826b044e16c438086fb00820cf462a86370442414c2d9824b048e2d2c8478bca83ab0e9c19e85b10e021bec02081d50c6e06c41ea83cd0b4a165c28a89530ea6268c30585eb0b7a30f47f78c7e8bd71bfc4d28701134631dc2f585dd13111d4e38085a90b4a091c3068bd90b7e101461e90f514dd07561ea8221079a06c42d887010b5216942cf90f30e4227740ea84f7048e18345ee85c10b7e10142738fe71086429c53541d593ba165c2d281b10b62088487987210a2a0f342d4859f048e07545ee85c10b7e101462184e71fce31f41f58a6883ab0f544ee860d0e02165c2d281b10b62088487987210a2a091c02086fb0ef207543a98a370c691d4e19e85b30fbe423c5ec45518d8208921eac33d036216c402087010df60f543a985510c6d1d4e1d386fd0b4a165c28a8953134d15464ee83d584420cf40d885b100821c0437f86fd0df616a42d2859f07aa1d4c2e085bf187610142738c77219229b431b824315922b141f383ed11ae43cc23481ff037a1e244aa83cf0aa11d4e19e85b100821c0437d85650b7a1d4c31b8fb68ea716c4135859f0b4a06c427383cd067a010438086fd0df60e941d0839b0726091c5ec8bdb203218d426b8ac50c1e2a4421090d715850f5611085b100821c0437d85db07aa1e3c31a863708ba43cc3a985db0b521694202883f048e273241fc03100821bfc37e86fb14fe177c4a281c90d3a26c450c47538b62088487985db079a06c42d485a50b3e170427384050ea6176c87789688ea700c402086ff0dfa1bec53f8a6d0ea6177c7f38a5512891e3e1e6833d03621bf42d485a50b3e091c5ec85c1187a139c2028c7f21ea135c53643d58bb60cf42d880410e021bf437d85a90b4a287431b89f9048e2f641ea8613080a1e3c41f4a1d8bb608842d890f307aa28740e485eb113d287637e86ff0e022b9401880410df61a7451589b18d0624e61238bdc87ab176c38086fd0b5216942028a7b21de227a1e6c1b10b620cf463790e9189a1bec02087010c6a039c60c863704d61174113824717aa16fc61b8fe518d90cf60d885b10082186c49c824107aa0cf43688611136231cc2ed85c1186e2f5412383cd18310cf61ea8939036200c463a8a1d0c8631b42df8bd5048e306419e80e6943b0f540d88a1d18e61c0437e85a50b3e139c61b8baf1589287637f80410df606c41ea803118ea1a7434d8939048216c432b85bd0b8226c45ea8643048e184c60c843b00ea08ec21a8f9d1f36227a1eac3a707a9282e03a8a1c87ab282c1ea864301be1b7c0d887010dfa16942cf8a2109ce3f9c5624a2194160f5432186130876037c36f89390482186c2d885c118862f74225824716c220dc0348a1d847a10dc1968a0d8a661b2a505c3d50c86037c36f85db1272090430d85b100821b4430883a7190617046218bdd048e20dc1e6c3cd00ea0ed411d83e504d643941ef8a0588ba40ca1eaca050b7a0f543688107176d0f5601886df0b3e28142de85a50362139c49c87010dfa0e9c6418c4309ae2b1430783b8867b010437d86ff0d3624e412085b10e42282c1ea8425067a43ca212c0310e021bf486689e487ab16c449c82411416167c2df861b0b661c0437f85a9074a0e841c9847f07aa0f1c1508601200a085422d8425145d282e135894308fe400c03a823a940b281432b89270dbe0e9c63e4a05927209042d88c7b0b822f5c1238c1d067b01d419e49c38dbe43824d8cc6d0b7a31ca4cec99d17f216f45fe499d8c3e071a49cc3a7036216c449c843b133a01cc21b499d9272) (ReplayFast.packedGroup 6 0x9ac14480c9042a00a435482ab03862f9a155c5b1047609ac2de90ff0b5206bc2cf8451088216c411d826b01ce0eec2df85db0dfa1524322865b0556070c5df42ab867a265452e884904a2146c155858707f11aa60ea81e303862fea1fbc1d30b7e075407381b100820f7c0f185b3074a0e8412086a9042a0fdc0cc8bd88d530e6c1d28269001a41fa1fbc45d035e16f40f1831107ee2b0462043f78b7e0e941d0839b07260fdc0cc901887ef16a40d7859f08a2110408e85490c3e0fda2a4c5a9035e167c22885bf0b7a0e841cd82eb08bd0fde22086ff0dfa275c4ea86591f650cf632c83b8842f047438089910c3a10620e9c1d30b82085c5ec85491879085e19e8643042d0cf60e985c117ae152461d421783aa0e941d081d30b82085c2d481af0b3e114435483f7043e1c042cb839b0726037c19e8441088a40646038b43048e003439e8491053e1f9c42946a983aa0e6c1d28269143616cc549454983a61bfc37e8ba10cf20b440ea844783c6066a19ec1d5074a0e8410b821f035e1c042d4859707260fdc4c88341001a1cf4248829f0e561d244e941d3835e16a42cf85c308a2074c2a48c7683a707542e181a70b5206bc2cf84510346111c0e98c3d0882117c32d85dd0679196e37f86fd154a18344c94647888610620e9c44703aa170c0d385a9035e167c22881a90b66165c1d283a107360e4c32181d303421244010845f088211147da8b4288bf1c0437f86fd15422a7c32d8a06888f31fc321845f01bd0fde0ea81af0b6216a42cb80e703421244188806d04750c561238c2484f327b40eac1af0e021bfc0ea83f70c860c5413c8601079b31842208c3a84f30fdc18a860f03aa1aa40188643106e0f3413c8441187611042008bc91626110456886df17ce1c84621427987ca0fdc18a860f03aa1aa43218279106e0f340d786ff0dfa2f3c63085bd186631a422383b7033a135c32e8c5f157a0f1c267431583aa0fdc32181af0e021bfc18a8c610c02278c619431583aa1aa401883f70c3e190c3238279106e0f340d780410dfe1bf437d86f30b52165c3ae871d1516275c4a58aa509220f1c06783150d362a5c48486810a2e06141b28bdd0d561e54418824f12211d7635481af0dfe1bf42d4859f220a1c0437f86010d5206bc37e85a90b3e1d742288a5c8ebb07541fb864315e61aa4018861f0c8a09e441b83bb035e1bcc28d87910eba105437185350ee51e4637e85a90b3e165c1fc84511516275c4a58491019200bc42443f78d5209e441b83bb035e010438086ff0dfa1bec5728ab912ca0c54487867f0d360f1c3008a7b113e146c63086ab0f221d741fb871d15410fde24f844107ed243e2d481af0dfa1c04354803103aa167c228895515411c760d785a90b3e1142354c279106e0f340ea81af0e021bfc2d4859f08a21aa438e85c30c02247c06f895312ba2a7c54383c7152a1a04487495d835e255636f907492a7010438086ff0df616942cf869b0d5a0f1c2738ab7150e2aac22086591881247e2d481af0b3e114402086ff0df61694305811d123e1a6c35683c709ce2a24542865908bd247e30585a9035e167c228891f02391c762d481af0b3e11440ea85bd0e3a190c305811d143e075438e86430c1616a40d7859f08a2047432b80410dfe1bec34e82ed0e42267238ec0df0d5209e441b81d50e3a247e0d786df0d7e41d420a471d81be16f42d481af0b3e114438085970d5a151438e8c3b08821afc54c471d8b3e06bc2cb86ad0a8a010437d86ff0d36037c35f87010e3a2aca354c3a70d511c761e3895c8d5307540d78c6b0d5216f44c68c608d5306bc1e68bcf18661c0437f895488bf1b7c1d38c8284f307540d787010dfa16a42cf845104f20474354861d154109e622f85a90b3e075413c846708ba20dc2d985a50b2e0e941d0839b072611042228b7918762d0c010871d123d1aa60ea85a9035e167c2288969079a117c13c84670e92117441b80410e020e941d0839b072625244e990e507be0f943548953076a40624a9c5a9035e167c22887010b4a165c1d2839b03d60ed45bc8be7051209846038757848e2642354c3b51875117e2d481af0b3e114413c8837079a075438086ff0b7a180420083e50d520f2422f46e78c220672354c4670e92117402087010dfa16a42d2859f0b2e00c4212861d21ca2594550844117922de458981e917ce0a242c7c9bb180d09e60ea874908ba20dc1e681af00821c0437e8af1179e254c01884250c3a15b4872896507be0f94619827918c216f46348447158a137c5d44447835e1d5a13cc7010dfa16a40d7859f08a22a8422384490dfe2b9418a85db03de170c13c86570dfa1bfc3808ae500621bcc56286790a320b44384858f0f261aa4373819d049e20c248fc04107be439448f495383aa06bc2d4859f08a2254c4b4c61d139d254e0d783cd179e30cc38086ff12a6255663485c30c020f941da8611033a197c1db4953835e30cc2d4859f08a2117438086ff0b7a31844a9861112922a7c2f183b492a706bc61983cd179e20dc0d785bd18c2010437f86fd033a0b444f786791636135400d8aff076d25160738c1308c624c246dcbcf08c62f2a41bc3cd07360e940738261035e16a42cb848b03aa0e4c41b8bcf1826091c4be90f706060a6a46bc7010dfa235a41bc3cd03aa20dc3a4846311b5))) (q (q (ReplayFast.packedGroup 6 0x10438086ff0df6035c06d80e718920efc6098c6104e217dc63283e50c7611741e040db97de018402087010dfe06c42fc81e31fe22fbc01f81a701ae31941388c130dfe1c040208061036217e40f185f707ca100458d806d004200dc01a813501b603541e38130836300fc0d38c6518c2263436941a78e021bec85c40d7807e010406b8c130362039c03683ab0042069c06a82ab07bd035e5f7806100821c0437f80d7035f0efc0d743118b521694029840681af035c110806107560df2155c00b0b520e9482d90d0834f01045f780610e021bfc0d341b197de035c632806100821c0437f8a05035f31840d3cfc90bf1035e01f80610e021bec31d848708ba31241df82ad18c100fe5f78b8501ae304c13783a507260a6403080410e021bec2d48597073600fc31b8c65092210943688c6920d22f3c13085bb048e1f1a01fcb8501ae304c5f7826f074a0e4c14c87010df618244a8863b007e317c0e386ad18d60bb44f5403f80c2010438086ff0b3e165c25f85450342071c17688a518d600fc1e385f718c2272c0e141a18e021bf406f89f90d7e27c206bc0e70756018402085a90b2e035c2dd860521a5035e07383ab0e021bf42cf859707361514012833900e2057400580d703421b1438a89630d7e29443c28a531309068606b86fd145207544b1860f0f06026c0d88c3281af16a42cf809d08ad0336038815e80c306bc06680610df616c402087010342035c4928c13004e18dc13582270496091c5a78311179d035e0d780cd17de018437d85b100821c0431b80d71421068606681af0df616c406b87010082018431b826b0c6a16a42cb848d21423f445f740d7819a06bc19685b10e021bec02080610c6e09ac19c822b182503360d380cd00ce06bc2d885a90b3e035c228801104b2068411e40d781ae00041554217958230ea06bc0cd06720b3c16680cd01ce0e9403089250742069c10b800d042a06bc020859f0b2e0e6c17582c70b7a416c1f0850b0a8a06fc61d844101ad085e0d3821701990aae06680e712be069a0d0c1a7019a019c07385b10e021bec02080610c6e18d42d9822d0342075c382421780ce422a066c5b10df6010438080610c6a117420c839b074a085c13082ab019a069c2d887010df60104030863508ba1bfc37e83150b7a11044b18c3b179226d452b824720b626cc4db85dd13150cf61d283a1001a416c10f8712862b085c37d85b100821c04030863508ba0aac1cd83a504c21bf41d0844112c62f2462089b5048e2e9417582d712fd085e10b81a68623004452b42ab834e0aac10bc011042d0aae0d38c070b5206bc2cf8451039616c438086fb0082018431b86350b4a085c00690af0e0a2c3c15583150c1a2284423802d00561fa41888948862b1bec2d880410e02018431a86370e0a16a40d7859f08a21bf42d288a3109200b401587e912960c462f9840e85572c3c1cd83a504c22094448802d0769085e0d38065211603362d887010df6010403086370c6a06bc2d4859720aa033424641d58dfa047454e86c10e29072e2208c0683531c0437e8736834f035c0d1c3a507420e6c1c9844508822d0a06bc6fb0b6201043808061146618d2030c5b303aa01842f9901b039606a4835806103aa17cc0e580d7035e06a480d85b3001616a42cb806b0921035e0e581d50b4a01842f985a9081e07fc1d283930536014c20281a7203601041f181a301ae0b2a0d1c21700c207542d285f30b52072c20781af034e07fc2e082ab074a0e4c14d81a30e3a078c18888e3200628e42338faf21fd0c4603083e5035e319461e878b07690aae2d285a900c207542f9894f0809085e0e581d50b4a01842f985a9081e014c0d481a30e3a41020e5c39b074a072c130806103aa0e842f9821f00a6013480d871d07ca06bc2d982ab20820d0482682168557319413cc3c91879072e03083a103aa0e942f9821f009a406c2d9906a8343019c053406183aa078c0d78061034209040d18199179d06860d785a90b3e11440d7806118ca07540f181a1169e072c5e782510331072e0d785c10b7e069c6198c6918c2112c321845e8343068407381d5035e16c402085a90b2e0e941d08067047643941ef8491062203240e980a7002208520d0c1af00c231940ea81e30b52167c2cb81cb0b8216fc22881a7186631a4630864308be112c5a785e707ea42f458d81a103a612420e5c1af00c2072c60942178b52165c1d2839309220a7c4be41d3801a1cf20e5c1af00c22f3c12382788363112c5a7406183aa06bc2d4859f0b2e0e941cd839303a616f42df84510556098410b8061000a000451681b1014e122c1a0897d03960a6a10bc39b074a098437f86fd18fe2f6461e8c230882091c4ca833d132501860e985bf07360e9415582610b5206bc2cf84510b7a07540f1804107ee110428d83df00c22f6c18a819880c311042df839b074a09842d481af0b3e114410b85a9035e165c248859f08a204742df839b074a09840ea83930682018c2a4861f0c1a401414d80cf019207240548061014d146e08e87010dfa16a42cb848b0e561c8c46d875712890fde0e985bf07360e9415582610b5206bc2cf845107420e4c80c8c07048e085c1d0839b074a0e4c80c824710a10aae0e985bf035e07540f185b1008216a42cb83a50742039c0d883df092202bc03683f70476) (ReplayFast.packedGroup 6 0x14c030870100821bfc2fb83e502c907062cf804d00a6018438080410dfe17dc1f28597035f15143568165a0ea04d61da8c428237090438086fd1f5606a2073c6ff0e02010403080530bf20e942fb804d08020e8408d8215026a039c61e8bc9124a163a08dc05300c21c0402086ff0bee0f9401f8fdd20d209e408d80e70dfe1c04020806100a617e40f185f7009a1bf437d8c4117ce1b4401881c304d6071431d86870d0606ba08dd06900a63f742d4859f009a1144030870100821bfc2fb84010bf200fc37e85a50b2e039c6218c410d5a1b442a284e7186e14dc54e8add15c22b0c307865d135a253450740e7807e014c030870100821bfc53a85f680a7013407386ad023601840b2803f0dfe1bf410b80531886320c22087790ce9014e10b8053023601840b2803f0dfe1bf44c682350382309433a821f180d08d610b811b00c2059401f86ff0dfa31fc33a8c3d043f135422083b2842f014c02680e70d5a046c03081650dfe1bf41d2839b0da2085c61486a714fe17a481881e305a2087c0da81b920b6099210fc6ff0dfa0e941cd82611786065c4db42178da200c402680e70d5a046c0e082170c861b7c83a8612842f0134073811b097e1e7481881cb85a2297a0e0c061221201320d7c3c715a9046e0298c1d009a039c3568c7d075600fc03080410b52167c2288c3b0b761104302811d0dbe31da073cbb10236039c029803f035e306429b803f0396107208dc06102ca039c2cf85970a8a00fc2d483a507420034008811b067a114410f85370d7e07042f541af826a019c85d804c81cf039c01f81a30839039e2d4859f08ae014c01f87010dfa0e941d0839b072614dc60c8c6d16aa111408e86bf1542190c20c8c6f08ba06ba029c0e7007e088438086fd0b52167c1d2839b08a2014c0d18265023a1afc4ca8aa1083218747fe87de80a7014c0d8c011036107062208c3680a70e941d08053043e00340d8c04d075604d482f405380a6039c299806102ca01341d581350e021bf4032800b20b60cf453886bf14c629ea073c03f009a01042cf859701ce1e3c2a240e7807e107401f80e7046a0cb4394411b8e021bfc1d283a120b600340088a7914ee087c2ef82ae81cf08a430886ca80a7014c01f8fcd1875014e09a804d0082085c22e83df007e16a42d285370d8a31b4207907d16ae003482b404d8e02014c13586fb036206f403083bf01ce013460e811b0c76117410b405380c20efc02680e7036206f401f85a90b2e0e941c9805309160a6c83d89b880a700fc03083bf01ce013460e83cd1ff9013602981c10099014e0d881bd01ce00fc03087010df616a42cb83a50726123414c863b05560c443bb404d81ce0e6c1d28261036206f403083bf007e010438086ff0b52167c1d080af009a0ab42fc8053042a00a422881d303460d044b78825023a2644154861f095211a407080ea855b0134073839b074a098403083bf0e021bec60e8565055a117431d907a855b06c403083bf01ce30740de803f055a440408d42ad9f861062026c1b1037a01841df80e7007e0e941c9829b009a0c5403080410e021bfc2fc82ad03c624c442a8bca809b06c40de83a501ce0e4c14d8061077e04d401f80410e021bfc37d859f0b2e0e8422e86350b720df42a283a700d6002c1fb85f90bee013410a43f78b2e169428a80e707360e941308c1d0aca31b4421853713410df6073826b00c20efc1be8c1d0aca089a1bec1b1037a04d403080410e021bfc1d283a10bf217dc10a804d20a10c5660e85652201014e03080410e021bfc1d283a10bf217dc0298214862300fc5be8841171d0aae07385a90b2e123403083bf007e41ec1fb41c180c2010438086ff0b5216942fc82ab0bed06c6030870100821bfc18a85f70bf216a42cb81b1091a122c09a81c1052a0c4486a41c1862a070401f4315836201841df8bf90b52165c245848d026a010414a89c0836301841df81b117f20c541be43f798ee30741d28393171a0a7c13989b886fb01841df8217842e00fa18ac061077e314401f87010df641ec232863b052a2e320d8c03f03620702155c213080d0706030870100821bfc2fb83e507922f9a0d8c061038104d6012801d026a24c407386ff0e02010403081b10bf216a42cb848d0eea2dd44a890c2836304d4030802501ce0efc60e41af8c0a256a09ac023004a04d20d3c22116de18f209ac06100820e9400e822107260a644a88007204d035e1258b60807f035c030803f077e31847ee8bcf0e02010437f85f903c6039c42a8c1281af30cc06b8c69026a31840308165076e1bf437f80610945035e06b8c65026a3184321806102ca195c1db8ae90bca19640f18788826b00fc7ee8bcf0b52167c22880610e02010437f85f903c6035c632819904821c8451c40d7807e009c02089251826035c0ee81e3026a31847ee8855179d04d602080d700c2059401f802703ba078c2f490fd00c2059437f86fd0d5a31ac353878c81af00fc4928c130756018402080d718c216ec31881350e4e317a09ac26b007e167c2cb84bf0a8a08ac19681bf03920b3a06bc03f004e018402087010dfe17e47ee81c9179e091c4f0403f826a035c01f83ab04d62fbc03080410e021bfc0e181e30bf231847e981ed21222c6a09ac0d704d62fbc03080410e021bfc0d740db80d61f9206bcbef00c2)) (q (ReplayFast.packedGroup 6 0x14e62b081368a6b157c09b451b801e083c0db4517801e083c0dc44eb87ea0ed2273c25900221b5419081ba8947003c0ff84a086c715b41b18754894306dc1a681b8893b144c098445f8402172c0db800103bd116601383e288ab01d421a442f868a06ea212c30f03fe16bc0ef442388b2167422a4419801e29ca207c69d0d46148c35e43f78afa1bc21e8c3ed07690f362eb90ac877f15cc1d9c57909a50ea611f834704750e9e29d806081bf148406f43a588ce107a1d0c60509210e6e1b3839386360cf21bec23f067a08ea1a0c60711b90cf615d834700a50c5626f83b6862308042e585fc855f0f1c24642798326064400c800f04f10ab60c6819121f50aae0c6818f0672055a13cc1ff00ad06862e981a084a710ec1dc4235832606340c888a70ffa02cc440422d8972193a112c01720bd087e28f82178af201820eac2bd14f9073e34a8b9a8383148c35d41bf8b8a2b7a0d8c50d099d06be2bd83730d2e1bba0d4c607047e08ec1a382bd04d1069e298832b0281068e006813683430094863419f8a621af20b2c5bf03690476033823b06d208f208dc5550ab61342076c0ab014a0af408140e78c0601a42278434806300c482340e580622b9a06fc0310939035e01880ec818700c481f4061806216b2029c0310751010621d845d086900fe30a8613048210ec5054031807e0eb403080410062181c2dd4031807e0eb403080410dfe1bf406b85bb0c0600c43688c7f0cee41a416880e5033a2f62018c0df01ae00fc03083ad008216ec1d2839b01ce0984072811b007e01cc0188a0d086500c637e87011366265425086ff136e00c401f860315ea104437985a50b3e014c2b38547018604748578c3d1766226c28e87190ede14e425f84d909d2267a08ecb5b089630f2061c6fd132a00fc03983ad0b3e0e6c00580c3105641045ad807b026e2332061c5a90b2e030c532849281cf037c06b803f00c20eb402085bb0c06308c073811d026b0904114411d807e180c8348c7f00c2047421d86190fbe00440dd8c3d05a22ecc091c4df0ccd047608e87df0451047601f83ad00c216a41d280690022029c01e81b70016030c01d810281cf283406fc0d7007e01841d680410b76180c61187010dfe16942cf83a507360cb416680df01ce09840cf90690bf231dc0df854318de13ac3a940e7865a00fc03083ad008216ec30182cf00e61b1437e80e701ca1f7c1118011036e002c0e78fff13e6109c80240e7806200fc03083ad008216ec30186fd0f06150c82440df8d8a00fc30186fb074a0e6c36886c118fe037c4fd906901cd046e21d861881af00fc1d68061008216ec06b86c502361b4435f80df0c1a00fc4fd842312c6190c08e8123074a0e6c0b29069026905961d2839b124e3f7409ac26113320892091c61b00c2010438086ff074a0e6c1c9829b12fa0984834892717fa17e41388fc8823b018402087010dfe1bf46128c1d0cea17dc26a83e50766301a08dc61b007e010437f86fb074a0e841cd83930062046c392869b0d3a13cc176811d12861c845f0900308fe048c498411d8c3600c408d8725023a1bfc02086fb0c3600c408d901d0e4904761d283a107360e4c1e88be08237035c362861b007e0e941c9811b023a0a6c0d18423200a0904112411d8236035c36285330c36010437f86fb026a407408e4135804600fc1d683a50726068414f806f177605ec18188e0823b00c436f8643143e3f7449c8224823700c436f861b008209ac13882730e92250c08d87210e5e2e5a08dc03f00821bfc37d8c01034e1a6c23f84f311f5035e30d803f075a018402087010dfa0e941c985bb0236047406b8721053604d48348165034610ac4f9861f15b9068e4a1842482cb1b443608fa717f904d630d83a50726035c390829b0dfe010437d869d05da018401f83ad0b76046c1cd826100a625f41238fa5177d035e030803f075a01042dd811d0dbe046c1d2839b01ae098449c80531332154437e88d71335035e08e86df0c3600fc1d687010dfa0e941c9906919061b4409a8add085e10ac4a1842505360a7c7ee801f1356002c00880d6826b186c01f86fd074a0e4c321861f0c3a287c7ee829b13ca10ac4f9411d8c3600fc37d83a507360e4c06f803113f618342118427156a26bc3a4826113ea41a414d8fdd124d046e030803f075a01042dd861b0df60e941cd83a70e761c9483480df006227ec073c2610c1a109c4d740e5807e181c30180e480a700fc211842b0235013629b841c807f013402980610e02010437f85f708020e941d085f9007e059410a80e70362068a073c16501ce16a42cf804d00a611444fd86df00c21c0402086ff0bee0f942cb81a9023a151435681348353059407385a90b3e0134029845113f61b94371861b00c21c0402086ff0bee00fc37e86f3074a0e4c29a86bf15422a9430f86450c3a275c54582a1019e0f1c0578909152e06140bb851704a504764fd861b0e020e941c98a99023a187c14d89d082cb039c2d4859f08a227ec36f80531fba16a42cf804d08a2018438080410dfe17dc1f28597074a0e6c0b281a904c206bc08dc7010dfa046c4c789ad0c1626a20d4c16501ce16a42cf8451038204743909074823b1c0408e81a903aa2a64116861f13a10596026805300c21c0402086ff0bee0f9401f853702ca1ab41e48c3682cb) (q (ReplayFast.packedGroup 6 0xcb416647958f2a2374450895092a709c46e648fb9f6637d23cac8dd11f61e544a8cdff1b32253e16b86e68f2b1e544a6c1071b3d252e01283ff0a060f823cac5af0f2a131c0128f9e91f7244403488fb12930edc1f6891f194123ee3ca84f70fca23ea46ecdad0ab7041c6c643a78aa6156c21b40df81be0e9c41b90dd1091213e22084149093213c4248dfe81bf037c1d380e711ba13be28584ee927314cc20a44ef8b5e009427783e091bb228446dcfb31be11ff646d8dbe87b7041c6d040e79f66379206fc3a70b6216bc03484730ffa135441b847d01ce10e421a85c3128a23741ed85711272037a46ec5b10b5e23724a2cb9109be2d8a49cc06109f6133a06fc84f1722037a427c4d7109d20de6f684df1b291ff61d388370ff924467ef8de691bb0ffc2f680610aea18d241bc83700d216c446e8ded08fa094c21a48dd8b6201a41dc843b086a11f448f8c9d03d223723cac5b1077210ec26485330f2920de2d8806916da20dc6dd43a78ffa244442483a7127237fc4a1cb651bed24e626a84df1272137c6cc84df09aa0f0c1d884d10a6610746cb43a7909213541d38dff164e01a4492c92507850e9e26a884909be2d8c2d884731b32133c268857109fe0e9a239c06908e6113421a493989e6133c6cc493189fe133a493c1cd04f524464888fb31bee01a41db892587da247c653491192223ecc37382d71b2d247e2d9874c92230edc1f686e700d216cc16b890f8e9a324a450cfb31141242e0f48ad103861546120855091f716cc1db83ed044a32a23fec7e51b661ff46d488fb09ae43746d648fb91f6228a484c45d0cb523ee6d48b690b6201a441bc47d086a10e406fc02501bd1ff66da88371b5a1ff426f8d8c8ffb228c03488fb0ff9087e10f843891f713cc26985330da2198434086c68ffb16c43fe48378b62135c4518069106d238e29484ce91c3154c03048dda1f2365246dc1071b1d235e7d98df6919b006c20083e0916f144c453c02507c113be1f283b689db13bc2cd84ec8dcf0ee43738666914b110455348a39f6636aa450c1071b2d227e1f583b6910311f40d0485387da0eda428c44f00c1213e26f8d98894b01a42d985b10f2a10d425280a89093135c26c8d9e8ffb0f1402083b88f07008c3fe474f83121d3a310c001219d039603280e4872717041c9454980ea15220d4c07503510aa615486208cb30c6c32c4225801a08923bcc5c70f051c862e3877884371704390421984360e7410c44258032109222fc5bf08bd211e1258226862316fc1884843867203323bec3af0ef91f9e01187e690830db43e340a186a602823a4c5290e911cee036873a894f009425344598bae116232dc5c90cb51c8e1bc87228e1b175c38645a984f216a2155c0710555067e195819e839f148c0e7458f86da163a206c6070819081e01182068e17157c385456b8ac615aa41bc4f7078a436c0208b028d1f1b7c16682cb065a0bb43668b250d1d20c6258810090570d54412c55d0db51ff618187fd0d5a0b2a3fec30305960b3c3f4c34505d50a0e2e88023050607823f3c5d5061a07823f2c30705951f7e15982988c43188423441c9856a0dbc0e48298894b12c40818101001a002c055801b09491f1e2ba86f08e9f147418b874e8f3b06340c8800102591e5603484368f231434269478f83260634485884f0162277a3c6c4830e311e2e36f868e8f1306340c7815a8f0b16ac2d083ad08a11e0e2de86af0bed1de62de86af0bf11dde01181de8eeb1dd470d84d91d491dd626b84db1c1d1dce19882cc8ee316dc00a904c8edf061c0c58185100a014445b475d864614ac0a047578c0a18e23a9c55d1429115630384548143028429c4749864a19bc35e473d857a041239dc605051e08fa06fd06501be411239bc3e1095a0f8a397c437095610e2395c2e10599115e2aa84568e5302a42aa84508e4f000c831472586720d02391c5810ddd1c86172867c851b003c4ec427f851a09fc029471d859a0c6416743598b2616541f1835907b90e4e1b381bb072641da10fc4ab0236134c10f84d08e33180c21c4715801a3eea389c193031e0e642d585a10746114405482610326063c00880a48e0b0b9483b4701825604bc01285148dff007406946fd8ca6180237dc3e503c617f2379c5ab0b42116a253c18d0322129a372c6d10c311b562de86af0bf900ae01581c48da7078c0e246c587ea0fac58a40c989620322356c3210632077a354c4df0d2f0fd41db468780d605ec425868382ae19762ac81368cb7100400d83de84cf0b2c1a282ce84c7098c1cb82668cb30e741ca831904ca06ca32ac46b1fc9193e15884a908d119161d783ab075a15e424685a30a2910f621e843f0ee118f600b81328c6316d42f9c1e103be0b2c1678369056a0c8417180528bd7149c28f83e084b7096c12e805282730d4409c45e58caa3f6c81b45dd8c06120c21a430980460c240f045ad8b96077a2d4c1ff001e00642df85cb1fae06e418785a583be0dbc18c80308aaf155c36d459f800206940ee45978476000c002854783ba16bc0db411d84b208ec11e811d0a8d032615b80c90201163e2ba86ee8b0f181c1b783670819159e1b986ee8acb18d431f82b9206d037e2b880de8a8f004412c86d509ce151c0dd455184d608ea2a3c3450a8d1526303834104760da42a3c2b500a5) (ReplayFast.packedGroup 6 0x17242dd439b85960b340dc839b037528762a9857500c1286e3038075066a0a1c11f4a19804604aa46ec8dd09a10e9e76f844b1a95085e1d38216942b0b942e081b494231b443314a0f860e1a8a3aec1b10a1a0c1c3f2863d0eba04ba506c2f5004627ec1654a0b836a1704371459784fa165a4b4c07112d2055a503ca051dc23b9c26d8e20940b28148068e26940b137c26c8f0493f70bdc191812a93f30af404a826893eb055c4f9c371059d165e0fd85968b3f0b8419782c88b2f09542cb85b50b62167a4f8c023212927be19c8071046d27b616281008b2f095413e85968a3f000417282cb0a070e4c16642b986de0ae40294437804a140c0a0812a843f16d410f8436842f147c10b49eb86320c7c33b49e18aea134a4efcf1904ee3b3a4eec26f04e63c0a4c8c4d71321275e0f488d693ab17042df8f3e936f155c33e44018b7a10024d7c011136d09e600c8278893716f44d742538ba2094a1ffc5c907fd037e03380de8553126c154494b8b92252a239c60308e523362e488cc916f174c45b42ad80460ab24e9c00d01de005402d49d1875a42724e7c3ab1f9d273622d8432886310ec21849cb9c22003c65949c988fa41923c1c4b92001167e0da859f036d16962df85a48413172c1048782823b019c08e44a38426003c0dc44018b8e196c20084a293870eb4851495587d62552223c2d1088d27062e88f8c8b5b08042d649b99da6181477d49b7837206ec0fe825a936717f416186529363180c80745a58b9616924d7c6af0ce926b636f86c6935715ec37649a984de37f24ccc4d51331269e139822a8aa30b442a8867a934b15ec378455d8d5e268c33b855d09d10fde1fb869a89471abc3bc85fd05862baa13cc2790945268e357867a934314cc219499f84e240a24cec6af0d3520ae33d882b0ced128e25189c903fe0c3c0ef81b905660dbc35680528b4b3f5c10081b90b4a06da174c2e90375266e1f283dc93330b4433e46518ca217042df8f7a932b0b5c525474f8dee1d3a4c9c5af0a261a821eac44b04a20f5205dc2770175264626f8e368edb1104540472d8e5a1db223bc48508ee01820ccc1eb0331263e22583b8931b03bc052498b9cae16f4729498986de0a62328cead0b7a3ac21fbc6a106e60fda1ffc3ff0a020f82116c651045a0b14161805a930f0c7c35e49859d2616f474b497f9cc216f472e497d84a206724b8c44b04a202124b4c3530479259602b83cb00b9257626c895c92c7136426b8d3092bf112c3f5495d89ae38f24adc4df129d25561e080410fd5254623583c48aa31a942f44199833215441bf4949848e412a492c0ef014523ee368903491af0b440cd48a38b6216bc2b2472983d643e237ec9e300b10f561ea83b484af27bc12b83b48dcf0fb418a45c389b20eda277c5910b3a122a252c3ed078111ee0f581f319b5112615b805287ab0f5430b428b89ae136472b42578c1e179a129c28b03c1040e28f84e881bf095c11e403f89de037c01f810321ba094a1e3c069089a0184238843484a70b4412982d100d2249425283c7033607a43738ca6878f1b9c6e141039092040c168825391ae1b9c45141039092094c39480690b6216bc1e383b9087610d41db83e507c200044a48449073a040a1e3c0690b8616c437e82eb073a0c84192847a84a701a42e185b104a60ee4175843b073a0c8419283c708691ca603484a58b6624d2224c261089223ea23dc5b10949040e2d785c3119a0bac1cb8399069e0d341a2894907c20f8c39b83ff020602a423d872902b92526000801b11bd12961dc84a5087611f421a44a58b620ee41db843b07ca252421a4253872e0d3c1a68253094925362d88335059e0dbc11f46fd865e0d3411e43c788e20f1c23e86fc88f711ec226494995d618024a2c3250d79250e0c7819301451a3e1f5868e91bf0d3c1a688df072e0d3c1a681030145237628f84f091b725346ff403f81be236c01f89451286251446e84df09aa134429982d10b6206741208949048e36424a4c067127208f246ec4d509a214cc46e494589aa236249cc32d149100fe06f803f12720b4437388d69273037c1688924807f037c16889250b6224e41dc819d048e183c308803f1ba524e606f82d10dcd24966d9890f8da2199a46dc849124a236c2d98065121d249603485b3121e25246f3490f820e3654429890e91f7098483648df815612dc051485186ce014a226c44d10a113ee2d784fb0bd6133a46ecfcd1b5522861f683c888731104576421788721cbc10b47958b22164c27847938b3a168c27847838032077a371c4cf09a6154c27843bf877e1232347c3ed194517be36e86c881bf037c277c5af0f05127e18182ca85a717bc35040e7860a0b2a06fc0df01ce13541698849093e381c6fb84ef171237b2277c4d508c629041e084f3076224e4266449fa1ba137c26a849f099e13cc6ca8a411b2d127e26a8df51bd6133c26884f30a660f0c1d8841c85a7212486e82d2889312c405342d389aa0b4c2678ded00d213cc49242d389aa133c26a894500d216c4268853b0a7e13fc030844d086a01a42d885790926228439740e78f2a13bc06f879511ba228c47d85c30bb6039c46b83b707d20ee41db849f1f661b9c22486d117062dfc1698661059a1a3c19686ab0d921e4c371870891bb1e542d883b90876237a450c5331492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17045dd904301be42d40ea41a98306061411982ff058e014c15b81a882931dcc050804f008609040d9805100720e4c04b8185026e14e42ce855f046609ec004814900d642d40d4c23f039a0ec40ea40a187260c740c581850142204414683490351052e0a5800a851b06140c58183026e14e415c8563102e207c30588208143005c1c98121012e062c0c283a1051a205402580a087430d4c1a4880f0446204a146c1850316206c09b865d0abe206426688b8814306140c5812110361e84821881304460a34407807302960d4c050881d026e205c2af8819099a13045a8844518b50e4e00b8065001a0a3418e8393074205a404b8183030a03ec061805306de08943dd82230f710e86032800d0316061440787b714590e4e0c58185012a1e84112428d831606143d0800a84f709040c28043009e01440d9823304f60a341d887bf00150a363e1800a84f71ef4005423f91fe088c4794233968209145e241d59206088c47b41cd91ea088c48041af848e092c59941a9869e0b320aac7b7001503360cb8b6704de2ef2062c22310e9025e0aa8071019a05542c68387070216140c481870316025c11987a70fde075405780ef018a031c07a80f7051a276411f885d035221940238045035e108c430885910de218c311827b0e8a07343b3877f08da1be4209886b10d2194c0a9873a83ab061c0c4818b019a08cc3f787a7012e055409388670ad6005c112800b001e011c43081d5072612dc258886308aa21941ee875283ab061c0c4818b0fde054c19981d50aee12c406481a9074208ea2bbc18703122184433886512660f741de8423168e311422288628ad716442bb858102ba0ccc36d86be8727040433882b7046d08fe0c3818910ce062c3f787a7002a0314063828d13b206a44328047084621841ee875310c508ce1c9809706e203340aa8183028a08fc06282b70ad608cc04a823d0b7218144ac82a084670dc411f82b7018a0f2c00b800b00ba16e418d82328ad7025c1c9818302aa0dc40a2823f018a0adc00681010b3a28d4166439382aa033404b8393002e06240c5879f001600340c4818b0fe605142b583411006108c30887f88727025c1b880cd03060e4c00686788727025c1b880cd03060e4c33cc0170bbf015c18d88b4872706240c58353001e068c13480a10ac60afc3fc88030c162002118c679099a037c3fd4097831203340c3818510ae15ac0c480cd030e061442b82310692221c04b83930a7221f21c9c0cd046206140c48887012e061c42b834903161fc40c185df10e60af44fc80c310a2003c18f886d07262d742258c3e8bbf03340c281890c22221a04bc189030e061442b818b0fe2025c04a887d0c2221ca118c155019a27440c5818503121fc40c38857030608fc385856b110e177c30282310de221cc2ca90b10c1a220a2efc0cd030a06240c388570ad605544e8818b0fe2060c11e823304820d4c04a89f9063e0c6418d800f110a145c436887120ee16fc5ae8c3f18f2112c2ef86168e1706240c280cd11121c2c43c46d98ac61b62385c189030e06143858856847f08fc11b85b1057a0d4c4fc80530632145a4e8c189030e061442b836706e621e4444870b8ad61b0444340cd819a0552119c23f047a0adc1a98052819b046418e8187030a033400b8233147e1c2c3d9906a917b12f44f64753877a31142228b468e17157c385806701f6025400580c30b7208f2385c13700e20d2400585b912d108ce0c58185001a010c514870b0ea6157c407882103460d241a084230c22205a066c12103160614066804b0086206440d88150466133c06f42338316061440c8a290466156426888b88467003400181a3146a0d4c1a48357046608f245cc18b030a15842ac8817103a22ce1d884c1186908ce2d8867c819b062c0c280cd10321f0c52140cd819a01c406f83af1fd9037e06f8c351756137c63840df81be2e8c26d8c3e81bf135c26c8bb4819b03342d980711fd903360c3818b030a274406688050f6600e40058187030a22f445c876f076201d40338c2f088a2d02066c0cd069e0d5c33e40cd93a2033406f8233026e158c33e4233830e062c0c288050f661dbc45e88b9116600e402783b1001641dc4568bc5032e22bc11982cc81bf061c0c5818500ce037c40287b31459037e066856b0cf903360c1831d058e292c066806705fe3fb402985b901bd292e0c3818b030a20143d98a43807241aa12cc06704b208da066c65d0199274600b8187031606144e8806700161ecc04b87a093a327442114a3f831606143d0906a8a070b9428148b586a6014c15d88b494730af40db415582aa3054519c1071739231615e82c1036522d615e805690db06240c2901510ed05561d78155058e089443684d314661342436c2ff060e0b1c0c481870a8214f43778a35116a049c08c84cf10be21bc09c86c110d922d61638189030e061442b88c7116a048436084cf0272231251ac34f026d28ce093815b14630d3c29a4a2d8072002a0aac2cd0ee60ebc1128155145a28a409b865d0abe1342517c4e509a128b60938a2b82a6134a514c189030e062c0c28857008620120aac017075e06240c381851fda410c0a7815510ae048426946bf8312061c434886d0d7e21ba428c31910a117ce2db80070be50a4e1498308944f0b2c166831b018528861868776943f) (ReplayFast.packedGroup 6 0x1e1449141d18d8a2c7c1f68c4e839b24140e6882f016e20520e6c193031a1c7a0e4c399074609820e0c1930322005c37e41af804a12720d4c5bf0945068e15d821c81c700540714183a10628620b6c2dd059505562df81b882a30744165414b819a07841ba805282930b942e0867a82870dac4f941018b7e083451c40df80de0362066c1df056a0782064c6d70aae28bc36d40c58a4a14ac26740bf8a46251205ec5211f3102862df87ce812f0dbc1b482ce810f005c095403b875a421201cc03b0232021c00a8039030e062c0c2880514521ecc04b80bd0015025e0c38039030a00ec0c58805009e22b404380f701ea1dbc3d98a29002a025c2c6858b070e0e142c28029116202fc46080c50ec6037c06480cd014103263d980af07f21d841e781f704e211bc05040c5830a061c01c80290076021c00a8a290ede062c402804f115a16342c5838520421d6c08088bb018a0324463867f0d26230c2f186aa8203061c0c287b30316427c40240df8bb640da062c75b204200e40c38185116200ec0c58805009e22b4043876f015e0c742c6858b070a0e042c280290c46032433f86e90f361d9423783bd117e031434a86ab1185032606683f90bb6178c4618531216d02fe0c3818511621ecc0c588050b1a162c1c383850bc203240fb827108d2002c05f80df117503262f087b30e721e0415480a1a13e22ea043c03b0072025c0c3818b030a00a40508087100a1dbc02788bd115a23042f08101117620c406482bd116222bc0a187390f021be4139824b1655050e1c3838503ee07e41378245165504062f0818b030a061c40282210b1a162c08088c706e6037c15486f91162186c15b829e820317840c281870b1a162c1c3861d08d2037e3c3875f07f203361de8121117d03162ed85e311861a540e040a1810e00e40c281870f660892043c1190077025c01c803b030e06240c28857024e219c043818b0fde1e9c00b800b0142216c15e8089020220c41e584b710ca0f744308863077a01cc0a88c45082621a2050c0170312061c01c87a7030a215c04b803b010e002c0c587ef018a12ec0668101056e0282066c187031200e43d38224818b005c0c4818700721e9c0c28857012e00ec043800b044201740e480a190ba088c0a7885e810f061c0c48221001e003413181af10b500ee0c38189007206140bd88568073028401c8371012e06240c1803b06320d3c02982c7018a0af40a18087002e0332043c03906e200ec1a781830632014c06282c5057a028404380970312003c0d185390ac60732062c0c5014200e41a781890316025c163837103060c6402980df056a005c02b40df82960522062c0a100720d3c0a3818903161ffc0d182c70ac61fdc3618802807707540b68349072e03140d48419002e028401c8097044206240c5803b03920524022814302a900ee01c81270142021c04b81890316259400181470076037a0d4c1a903ab05ec01c41a9802e031405080870072025c11081890316049c0b68397069226240a48143028e00ec0078154807704041e58831096e10cc1ee81af007505b601c816d002e0314050808706e2025c0c48183028a014c0a180cd001e068c29c856303520b140e6c1af1122226c3058898835306240c580df835e1fca066c0cd01be0adc15a805682db005c0508087007206240c5839d072a0c7c18d814702f6049c4b281a30b3a157c2b181010461055606680df81be002a0a4c7f50fe6088c3fb40c58142021c01c8371012e08840c18353018a05240a5c0171169052604b8221010e003c13140c5873a097c00786588143046401c40878072046400b800d0312062c04380ef00c61e7c005408780720dc40c180a101f6021c0b48052810f025c1108039014203ec0628087012a005c00683710312033400580df05f60a6206fc7ab04461eb2066c7af0015031617b80c28143005c006803906e2025c11081890306062c2ef80570fe607243fa8223028a1fda01dc189112e224c44a8891111e104c1de8c448073025c11081890306062c0c280390fe202840068169012a03bc07d8873018a00644c48875044621e4428803b030a062443b887310e206cc06640c5831200e40c280a100ca00343d4800a8143062c0c2818900721fc404b8221014221cc1a9811081430524007818b030a062401c87f10f52025c11080a10076410c43c814b018902861208149001e025c1108659031606140c480390fe21ea40c181b3069e028443a822301be21e20a5c03b029607220a4c097007206140c48221029205540d788728297052c833415586a6097a0a4c18b030a062401c87f1012e0e5c15e82b710e621d411188790292011c0d182330a7221ec2af887d076221fa0a4c185031200e43d480df802e410a050c36f089100e61c98a170142013c02180390726025c11080df035205240b688c5216606ca0a4c1850abe04dc1cb835302aa23c40358101117a12dc0a4416d81be0284028804300720e4c04b8221024206140b6813706a61edc0a584cd039a12dc22d416d824215842ac816d099a073415e825e839b061447588e511ce23b445988e88353037c0508393063a060c0c2834f0a720bfc02982bd058a23c40a4c8e70c1623ba06fc0a100a2013c02180390726048418e8097030a09040a4834f146a14e432e859d0abe13340d481b70b66)) (q (ReplayFast.packedGroup 6 0xab40c78157065a0f5c27b8107177100b660b8947170d00ae1d18391055a0a642d3839f031e0e642d08191005601ec007800d09d2097c0fc802d182e2e1c5aa8bad17a609bc1228973111a044c465402d80060e7c1cc83a30722041c0168b9e80f700ac00085a706d616643ce851501660ab41cf83990b420e8c1c8807b002213a413083a3073e0854001839105320aa4046802d175a2f4c0f480a504de2e1a052c18f0322246c4458113119100b60c6818f02ae0cb4016407b855a02cc015800106d6169c2cc879d0a2a07e40c6819102560bb41d183910532023403d894715f9023600185330b3206340c78391184e055c377832d0d9a308430185cf08fa18fa03dc18d0056000c1d18391055a0a640c78ab100f501fe06e8245104501ee0c6819100020dac1cf8193031e0e641d18391005a2e1c5aa826f01ba1fd44048811105a163c41c810b021215bc1b2873102e900b60838ffb16c500ae15681f9055a02cc0c885a70b32063401582ed0e02021c097851302561f941d1839105320014016807b162a0f1422e808d079501ee15680b30322169c2cc818d00560bb43808087025e144c09587e507460e4414c8005005a07540c985ab00fe302c5a4826f01ba01ec203882e80f70e8c1c8829900f501fe15680b30322169c2cc818d00560bb43808087025e144c09587e507460e4414c81d5078601ee1f2807a80570ab4059818d032200ac18387e506d606bc043807f03a9023630186f3086901fe2d385ab080e0e8c1c88299011a01ee002802d075a01ec0e881f7085601fc2dd408d8326063441d89bd016223f203fc39f07321c0c2df82ea80f70e641d181cd070e1bcc1328078805b0eb42d3818f0b5603b44a1808d080e07242108427035a2ddc0e685bb0b8e0742015c3a307220ab414c80b3075a169c2cc8193031a063c2d581910e0200ac03480a500163fb40468421004a04a46028be516ee2c44203823504de07340168834805709ec0c885a70b32063438083a307220ab414c80b3075a064c0c7802b16da2cdc03d8421085a002c7f68129160e0374406882900fe211203dc3ad055a064c0c680790852002c7f68129160e08cc06e893d109900ae0c885a70b32063438080b3005600ea03cc193031a063c03d8747016a25bc03c88ce816b02c405a890680570e8c1c882ad053202cc0c9818d031e005c094802b16e62cf4586823301ba24f44068829109a01fc21088448057064c4a38b2d15fa00ac125882880570644125802b112908ce0c9818f11a620d403c8974816716642d080b30a8907e65f98107173102ce156818d032207e45f68233031a0ab40fc8bed182206445c080b302560bb44a340b38462129c0fc85ab077e0e8c1c882ad05322fb46088b8104de02cc26584f3188e064c0c78191000a000400b894316322d341e780dd0fea2024089883281672e040c685ab03221e740968005002e250c58c8b4d08ae02ca0fcc4a704620ab429985ab07460e440fc8c0b07420efc14c8b7308ca105c0c9818f087601ec0548b3c87430e441cf8399055a0e8c5f0818d032208ce00e812b05da01ac0c9818d022a022a0fcc2330a661d0403581f8846708c41d18391055a0a64119841305da08c40c684130a66063c1d08157058e0fe21d0c06507422cb2209c4a716f606340c8812f010e13cc57e89f716ed0fe62538b7b055a2db40c6875d172a064c0c881c503c60fe427983c30d1a0f942f1805f17162bf40b281e916d10fe60f182ad16da0ebc2d3879d14163fb45b481e915f908ce0c684a7055a14cc0c7823302ae0cb47fa83d79ff62fa2119c599072206343ae86ef0b56129c1df85a10322000c0028065025a13cc2298233051a07341c380b30f2e2c52119c5330b4e064c2d58191080e101402b85f50c7608cc20f408d8326063c4a1808d01490a360c9819105190f3e3cb8ba687972bf42358b2287433f845c043958c5a17da1b5c18d03220daa1c9c5a107321b6c1188c1117da319c5a6826f04961b444bd42a99602041c58e40b7888a092c37240b38326063403d80dd0e8d01ee0c9818d055201ec059807f101e02dc41140b3832606340c78809016e201203dc18d031e01f4059807b115d0aa61c9807b05510e4e0c9818f104e01fc4054387873e0e641d1839115f22d241f68b42870b16640c6818f0b4215141c0c06b02b10d4e233826384e627120e8c35303a230aa0edc2010b96076a130c6e117e508c6131839907460984118826486d70c1c095435383a230e41f98b1084c7098c002800307320e8c1a9423386d6311c1198c5286d711942358c6286a7415c13242fb8a66107215cc18d031e0562154c18d031e234405888ba851b005c02c427b87320e8c132426387320e8c389826484c316642d08544847f064c0c6873f0f1d08ce231846716f507e60c9818d0dfd07de2cc85ab07ae173424941d596c6041c5c341cd832606340e640e3875a038a04fc4830535023604f808d0f0a3fb40e481d5011a1e1404f82410876169c2d081f703f2134426984f100160b9409482ca8463169c2cc818d0b5603920fcc5430e2507de0fb800b03f200941198107046108ce58e83d1189508c61cf839907460e445b18aa3202507e61cf839907460e4460b8107173d07de3898193031a07dc24186fe83ef064c0c683a307220a6c04541d5811a) (ReplayFast.packedGroup 6 0x16d42d882c7058617f20a7c50b004a051e05084ce826316bc33d40b9895a12ec06940558b5e1a8433682ca80730fac1e58aac806701541f28039161606240c5803280ab02046048025146630546018039161602e41f085c9099e306c26a8696807302e40408c09146630540c3818b0072006c4668c1b0c7a04c402a8bdf029e0a9c007804900862f040f58147100d053e0408c09017200e45198c15003618f41d7800b029e0b3a02ac01b0bae1c3402a81de830b0bb41e940b981023024519850b182902060c5818503aa020405c8b70810312745858081167628cc60a83af0e29075624e8b0b03aa303c0408b3b146630541d784650e2a2dc224ecc030312062c24e44a3a0e60f0a0eacc030312062c0ea8b0b093b0fb401941d5946630540408b3b00d20ebc3a64081946630540ea849d099602045b88077075e0d261be855f069107566018a33182a134c299854320ba303a040c49d180602046078a33182a062c0c2854300e6134c0ea8603183e11ac05c449d980602046078a3311b23052040c1870316110c040434986fa212c1a481368923089451a41a78262069c350447788ca123a237c4a104c911a651182cc81fb014c07e80a288b311ac819445787d63f8a229c997025614140a0444d892a23e44cb42f580a6063c10681b682db0bd40b643e389a6133c1f187370ae6154c2f5806082ef174c1f186a30afa0db431786f081d303a43838176889315cc2558060885b14b435c442b8756287a214c5c713390e5e14081d887170e2c1cb8298884f112c125861886330b3418c82ce88431344267853b09fa018220cc44b07a1105e2588060882b119c3234319863210341a085870061104e2eb877a880b07cc0cd43f980ba015c25d840487af119449043cf87860f2e2799071076d0f1e22087ea877f118c7f24041878201041da43a187d60fd467c41b18a860e8426940b58a1a02d40d843a18b62150c03983a08747134c1d0c1d509a10e7e18183cc873711143724399859a1c740184393802e00ea1c8c005000202aa1c3c38b072e0a7a1c2c57309210e061bb86ee81d70e3c37740e18c9e03840754215842a3f1a194c32900a50d762b684990e1105de1ae817682b7055c0ad80730a890df63938bba86d714c419586b886cb1a442bd86ee81d712a4075435986b2091c1288d5886b334ec1258e8c868b3c8c3218f24867b36fc4ee8ed48667078406686ad059e0c761a2836900a507de2e58023060616f409781f70b750b1e2d885b5157d0ae63618228855b16e449a42ab872e0e2c11e82370c0a0a82154ccab020e3322146c527162d09fe25580a684f71dd474f8ec309be3852130c9911e2a136c718425f92ba3c6a075c2b101d5096e2b98358825b175c22c87370ae60182050c12d026614ac050423f803a05ec09642358eba1434515811e8153007405442338b9200944ab82a70a16252c2b98737046314f4030421f866625a2102c6430c4d0646101820500a502f60c88e8d0b623a2c05e84411d1e10ec2258d3700d210d422e891f043b129466141919d2616c474580bd08823a3c21d844b1a6e01a421a8573042e3a4429d894b0321085e0838e0c805700ac1cd42158056140a0fcc02b0a3d07de01585f283ab00ac10b41d18056087a0e6c02b1439052e015814a839300ac4d741c18056169208ec02b023906ce0158476832700ac226419180560f1a0c7c02b04b50636015827e825f00ac318411380560df2084c02b0a9103b6015833c806300ac01840d78056035a030c02b00c1014e0158052817b14cc05e8e8f01da105205ec9850da214cc0848e9102263a3405e8e990b6216bc30986c70c821b7436f90e71d29044e0848e911d1603b41dc84d5122504267458fef130903b622e89850b6216bc36886130d8e190436e861d0c6a3a5205ec50909a61424012802b0b5e0f8c2b98737099e13ec47040b58b5e008c18681df0d4217c4194866b0a521af2059c06f0f1902a60bd8997014b04b4050c31d0281027e283854109a501fe00780a080f701bc2ee407984ee2712015c2ab005500b60f4819a805700ac2d38599031a16ac07282ad005a2cdc0168b3d00561e241968ffb00f22cb2016c02b005a01e60c6818f070100b603b807b005a08c40c985ab0b420e8c1c88453055a0a6404f80a500f21174054864718222fb458c807f179902a60c98c0517ca2c445e3807f84de01fa052c3a3073e08542d085ab00ee114c1188afd16d22db45b98b8116ee09140f484431229027e016802b031a063c04f8b8116ee110c0e0800302b1027e01683a307220ab414c85a10b5601dc22982310b3201e422e848d094e25b45d38c3118ba023626c898e80f70ab4016823100561e242d38193031a063c2d585a107460e440c8807b002e021c007828d00ae084c09680bd080a0b1c25381bb08a21704054808d015e0a6411f8079072614dc5a9408d870a075203dc18d031e00ac0ac802d046200ac3c4839f031a0e8c0c88003000a04ac16381bb036616fc10e402d80e60ae4015c193031a0e8c1c882ad016600ac00e806f0116027c069402b8166150c156818d032200ac279812f025a0c1c012802d17e62ffc27b8be8805b06440c6802b09e604b4012812f060e0bb4016808d00f6309c27b8c0a811b2e5427b8b7a80f706440c684f3025a0094002812f060e))) (q (q (ReplayFast.packedGroup 6 0x1d4e7d984d50e611d260118207060607843a3c28704fa0b3a35cc6b917360c94165474588ce123a3a0c32d0c5f27f40cd45ef88c62faa2bac32d0bdd12062ba84808857062c16741a18d5e06843a044298a6e0b4a0d0c42b0342144c31784288e83068428983f685a71c4420f83bd21b505de1838513116e0b4c0bb419f823e0c1c0c54055833e144c183805502ed1cfe16887e48e73135c7d940bf8fca0c1c05f8a0e8d770bb435d43df87ca0f7a39bc463091d1cc6268872d8a663e82384c2710e111cae29b84f71fc613241d8804c87bf1cac1ef465b8cb61cae22e848e8e43118c1388c588e1b117438642ad80ce0ab238fc44114891c66033874c8e2700340eb470f88861faa386c02113c63032385c3e507850ae67e682b90c311c2623189c48e0f110c59c4703a1321aea380c6cf13311bfe0f481c4825f008c0974551876e13542a8819a8dfb175451046fb859a0b2c2d386f9865a1b3c36446f589ee27da0cfc513033e05da379c4f715051bc6007821487ff0ffc2ae46e987da1c42370c1e9038a24bc01645838b7e160a36ec16d0606127c01882ce8db300ac362c2d1121d117e01185ac806307fc00c8425006207620edc1db0062117a35fc5cb09391aee1e186fb038906ce0d983dc87c7142c01283e28d3b0c0c7e3442b8b7a10aa0ebc3ab03ad108627184208d37119c56044cb84de211a199c33309a5040e26581028b0f15c42c3464788c6191a0bfc17f01a518ce18285d500460db22f6c3690535161619c81d089031a6c4c386a28843108429f84d088eb0d2c412438588ea12021a8c35104ee09cc76943519b7a09c46e541318c3604c2099c001000610d42da83de82630cf413b8952814b029409941058b0a0e1415340db82620d4433a4093803a036a022c2c1096e024c02281048bcb1b4472b435186a21b6a2b2c01700b90e3e1288d2884d3044c11d83a9071e09a2295c6d11efd0cbe12586bb1a7d0426008860a81db0c6418d832f066a03b4084450f848e2a8a23ec3251575058e396816283a305ec035884b02ae0b241a7865c825b175c267812d09a503ae039854303a1001630185cf08fa009481d8881000a413c28784b901d617b431940eb8b9e17940758564897b14ac25e869d03e63b8a35ec603075a2b7a35dc251048e35720b8c6d11e71001623e85cf0c0618e40b880050701174e29f85d28d5b15941c086ef0c720e3c81546ab896a116a350cf150d3f041c718447b88f6066a34ec1e90979179e0f685e68a3f147c68882511b49140612582471a71001623e86030a0215d44e480050e311a561378aae81c3038430b41fb83f607f4029412f860604ba194c4410c310aee15d83288d273d240838e4084fb09f419780528d231b7c102468b8af2034a33cc32505d502fe05f869c825b009c09646778a1e15cc827419f860e067a316c1c7035f11740d745b180ea0e8a201c00f12b1031606286e2835f09ac24a419f835e067c4c9439783d613c21cac5b10729073626784d30b8e0ebc2de8703085216ac35784e30c5a073420185f68407080c1cb40c182260cd4060467189a20b34518815c8cdb06c42c7466b848a259a32cc00d0c15189e01183030c4d193e0ce82d1093d18c62d88071129a08f20c4c01f0311189e2d7836c863b0c8418e461d809e021a0a0c32302810c6e18d83210595182e1d6908c8beb1a9c3454481890201822f9c1ed21b117c60ef81e103c609ac81989db15d10d5e1ab86d88bd7091c56745df82d611422eec9b30bed15ae2ee856b1b7117764ef826f04e63b922e9c53b00c10f862208fb3076a13541f283e08b571abc21486a106e61f1a2d3c6770cfa14a485b4437804a10dc09942d98c9a0b62157c579055d05e61868178825b154c2f5812c8b4b1abc2de85c70e4217f42d0c4b9080d128e1f584a30e1d15762de855c86bb1bd41ae41678042059a096c0270259167619b89f48b3327544c24539864214e2063c57f018d0e5e00f83968b1f0eb44d8458d865e1caa13cc00f04f113ee24384fa8aaf0d2c2ab44498aaa1122149c5d1052502060408c088b171abc2de867506a2268a2c3c52300c116162e788a68b030dd41b7812a8a3f091c28f457b8af215ec31f40dd81ba112c7d145018af215ec31a448b8af20184280848a8ad715ac6ef457d8a4a04aa2bbce4904e238c22b5c2711b8d11e6069848908f1158e0838d028abf041c75f454994123b0223cc47900c100c61b480308a730aec8164531856e014a295c4bd19ea07ac66a449b88d6098a1f0c49b13021de2199c307023e143442083e081cf039c18285d506650f8616584d3099e0f8435185c70e9108f60388339125a0e6411e4177804a0eac183811f0ba605dc2dd42e385be0b8c029451f84963432284c44521511416321861288b309cc22c4503848201fa27ec339063113ee010904489e30714497819a8383008c0e040c787560eb4063848c89b7041c7af44cd95f63a7a25eccc51d4207b473d44bb86e2014a195c53106561aea130ce7b1d060fac73e425f84c2097c79c44a79ab6091c69e42c5897a0b1481b85c50ca51276011830306d90c561f5831487c30b3c350869f0b9a21021e5c001061a069a1b6c33305950b0e29f85950b22134c2bc89cc83ab3f1c85b814883171a8434e836d1349062606681e10d5a0c720c3c39d1576) (ReplayFast.packedGroup 6 0x17b623585ec903f39ec138881a903b00740bd80df01260adc14d833706de07422f6cdad192a3634078c3ed0b85023e00e83ad177605ec03980df0126023c07885ed02ad206e4e28ea6889312dc22480929033007c8284817865a269a40acaa91cfd204e24d8ebc902311a44da813913c9069e2ea8023061a14340d347fb84821fea0c1c30302f6265c50681828d6b1cdc66345dd8d6a1772407c4f70f1520363688614900f0b2c403842a8fd3126c6d641f78b96081c011830303ee1fa40f080cd070e0a7c175833705911fa600f8207060605ec843899683171abc0c5419f8b8e067c3f2811f0d661abc3f442df925600740bd82cb132e04ac16f9082901711ac84b480987e6291a402c0eb0939174e10b8e9084c309842e988051d51201e16886a50cc5201640187ff9c22041c75545d384c2174c3ff88018d223ad23ffceb700723a722e9c8010ffe180c57d804187d601cc020457580de3efa05fc11f0aea02fa210c60300d211cc1d184210ba520064008ebf1007180c11948018c0601cc11989551d3d098625e82610d23041c709426184c212f434887ff820e385a229c7e5060e00740bd89fb08a51fee21d86e48d231a447578ea307d62ab47f184f31d96047c18384fd065a265c74a8ffb1b611fce08389ca8f87426c04947678c0e1c9449682a18566025c15046918ef613f410b44bd84c21d9c1d784bd1d523adc75c86911b563a743bd8e8f20de0bb41e98cc70e2a257c69e46919fd22aa4176906f1d1d12f613087670a8616c425e8ead1d5e3a3413886910f1308d475944bd8a86134c27984bd0f123b1c4a88dae8f131e244a88aad1d451e265568da6897b150c26984f3097a3a843c489f7199512f62a184d309e616c43c48aad09791e262a184d1075e1f0a3b3ceab1d6a3afc76087671b5a195474f47679d7e1d9c1d68015107a34fc27e873d1d211d9e66485f309fa3a423b1c3ad1fd917662ec85ba8cef11ac03c45538dbe36d2130ce7f04c2142e4bb8e8084c3150c26984f31cfa09841e143338a1a0cca200c84b02f619dc2a2855902ad06ce0838e24829f0eac2de901108010136221804c820b018c2aa85591319012e025814f0209012e28584d3099e154c285810500420eac5dd823f027a012c0d9414f82f6053a25ec4bd1d4643647454187830e17f418d80528ec312dc099475f82da0bf43b1473d84963faa376c6df1df5082e1058ff68a4f137c4c74105a1da0412096c9c520663d92082c1050259143e26f866082e70c640b985b087c71e2c17683dd85960b447d842058dbe09cc10242a79356278437642338a8601cc1d1412da1da04b20b9c32d0a661b32096c78907ba142c11a82a7025a14cc1198eb91b563af473f86cd02e63fa2119c50b025a0f7411983e31df60e5c7c443e3854e14cc285812d046608d41ee83e31bf236f43b38df287c7142c26784d507c616d409683dd046a009411e83510a4e1cf477f850f1e651cf63b089c48a4f3b7c2878f12885b009401d43fd885a17e2082c5270209068e0dc81a303750f761fe83dd0a4f0854172800f059a0a9c0a9814e87bb1044082c50b004a133c37187930a4e04141ee40bb88ce02ea1fec2350ebe0ff4012850b054e133c29984d50fe6369a1fec75f0e7a1b842858025054e133c29984d50aa6150420f87f308ba0f74146806107fa326a3afc7890ebe1cf411987fb0ffe3b2c8528e988fff2aa41cb8f408ebf1cf43c487ff0ff62aa43af8e948fff1cf411987890ff61ffc17682cf054e054c7fc47ff928e07140f58fe91e791fee1f187f98b6a08f23fbcaa91d2d0ca636883288e7b121c39e47638b2e16340294683867201c4421858d0d051cf61f185b50ec608f439e47f58c0a08f239ec3e30b9e08d439e47f38ec2107a39ecdb90e7a3b3a3f8c26b13891d5e2218a808a5f14bc279892907491cf677483531dc917c60088214820b142c08245ab804e17c2197c5c70b55036e2d780da850f088419741a18b92068213ec28704f90e562e2839484b715c412d41778b9205da081c553020516c630385b089630ebc80442af895a0aba18ec2b50639031e25880c6879717541e540478c0a011a1a6c25107350aae175834d055508f6837823d06de24b2297c78b02e6269a289c33705c5121e2eb849c8703269c75142c78a7a28ba147c2c70c720e0431a40a987562eec28988b7047e012c29780a882cf041c708409181de024a023c5cf0756059c24384fb00da0a3c010875701aa08ec25c804701221cf23f7c2e305951f3e38a8cb2843f355c38a8ce2813705ec10f815701361a1a3e3cd5f0e2a33aa3e1c71506911efe0838cb28f7713cc17689968f73041c65747b7865a1d0a263c41f098e0f123d9c1071c851ebe3c78ce68f5b32bc00d8e328e2736543898c928f570eec30d846b053a0a8c3e547a9820e38e23d3c1071c651e860838e3e8f3f041c71a479d820e397a3cdc11f1e651e3e1f683ce8f1b13cc0a347898b9e0f8a3c3c4af09191b562e386d486fb136426b8e60813b2eec04e837c8f0b0fcc2f3478187da01023bfc77519911dee1388fa502e608aa3bcc43b00f51dd600b86588edf09144b047678d9a0cb40f58ff1059d1d962318447938a09ac24f844713e11d8e01282a70a1614cc267841f09aa1d8622e899b076d1d7e23380788ebb0b7c3adc2f70595)) (q (ReplayFast.packedGroup 6 0x9f62aa8544840703bc006805683bb0ff42fd40458ba201bc2418295008a01ea0a0ccb31ca6284c719412b8b7a1772076c20300a503561f583ed1a01011600f80d5008a0772061c15f01860562024c0490096186c076812b1b5209f473e814113fe41ba13ec89d02830124025861b01da04ac6d48e8d0282096e5548e7c8283012c30d80ed1b523a340a088051d510506025861b01da14bc3198eb2825705040954177949219420a0c16f009104ae30d80ed0092012c74683af02ee39f4138817b046a0074759827d0092051c27f81c705da0b2c0a0812a82ef10540c1404982ee012475a825b1d02186c1e5830d1b5a09dc15b430d8c360c32024c4fd009105de30d81768093186c024425b8c36144a0bbc04902ee06f418687670d2214dc12d430d80921fe40388339079613f4200425b820e0e946c6417792ee2274024c1771d2201246d68539011f2aa4740404982ee3a441e58049011e096c1868e911d0209c401083ab04fb271422e827c861b02a4762425b80923a04138898304b5023e04783ca856f119c02a830c82ef085c28982b712ee041c5548d8c80ab05dc02a42b7842e1524208806b0796008428983ab02f625dc138822b065a212c0ab825b0ab209f4242854484b705ec03580211096055c12d82b68a930f2c2898691011f11fc047881c8093009c1d5904d03060c0c0bd8049082514e61e5839f8bae0c0c1cf80972155144e24383ca8923006432c43cb831a1ffa1c2c07100960e121dfce8f049634f2186c9c51d890bee2b98544856f15642a2427d9776125404982b70086160414d42698f8612520c6c0ed031a36c475182fb0e3e3ae20c6c07902de0c32076c51301d905be03683af1f7e0ce452f817b0e3a212c0ab853d146a0d3c0c6862081db03b413482fb02de36ac73f8277061a0ccc1df426985f63a74186807900da0ebc19c8a5f02f6212c0ab853d09221e3c663423b8a8616c2076c23b01da3a740b78fe50d7e3ada076c30d00f216c4076831902a627c4506827c84770c3403c8289075e0f2c036849f093a1afc13489f10b6a003429c823a855701c419c8a5f0e3a0aaa289c5ef06190f2e0369078877f271475e43858c0e0e121d9c5bd0cf90e162a1877d0e5e0ecc249430d8a920e1418682fb08723ad21c3c26b02250c2626b898e8227081c2e5860700ea0c240898ad6870b152474f82fb0e6e3a7204dc3ad00ea3efc303833901361c92186c2fb020e1cdc709426986060a2448e89f10b6a0544190826885f713f403c421d8b8e17ea0b7c46308d636aa03cc079043a36c40b78e951d4600e476386bf15523a1210ec07902de3a8c1d7821d0e2a35041868eb908860bec1a4430d813a05ba10ec0791d4633341f683cf02dd02862a1879080f30284745816f06663a6410e8da508d63f9474986bf00f239e210ec0a102de3a2c1d7830d043a1c543238d368703010c068421d88c6028410e8e8a861b3a3c04ec3af0aea02741c242a98a1a0c3437e88d5079505e6271893081430eec154841101420a8c231816f02f20a7411a8731054e0e04139852f13ce204474443819b6a1c246d1417981420aa40b7851302f2127418185cb059e0cb41c083bf1b5e14bc76443818702369a0bcc50d0fce1bf40bc8375070d144e1dd84110546118c11a849d06060a9c2e582cf08120cb44d38da7192a154c1f68a6681430aa40b7851302de0aa4398801d02f62f8c0504513875e1c54396834885bf0ee41e2843b08ba10ca154c16f05520b7c6d5823510250b7e15482df02de0ebc38a817b00d6105473f827104560cb434382cd069e055a1a4c3af069110560bd8303141a127c16782670406144c17542a985be0aa40b784150ba51a2e1818817059d174e3ba80730a86134433884d5065a269c4c78d0c882b0b7c3ba838502dd0b7e1548415198e0b7c6d584bd88d6129216fc2a9082a05bc11a8ebd003a331c0bd86df1c261b9c75d878d05bd10560b784150a86134c279850709fe064c51b803c882b05bc20a880500e6150c338832d134e368c39e8d0c882b0ebc0378fbf013a00741d7806f0026002a04ec3af0a86027439343cb8a1a0f2a154ce9d05521dd40b788051cf62aa41c28da6855305bc4028e7b04e22aa41548da6870b0ebc2a1834986921342154c16f075e01bc7df83331d4e004c345808e813b02740b58673007a13fc1c2416f82de1522131c7151a7d05be2e98e911d3e098c25e841102de3a0413882a91b5a1eac11284151a7d05be18182091d7e0fac8528dad02de2b3225ec5d31d22098c1dd8eb50d6a3a0425e8271033e3b143f487750d16207235ac073002e00ec1dd83030c663b1426687e88ba71cdc2e942a988c60aa22e9c691042e0eec2e98633033e09822e9c2630776041c2e982610eea387440f8e0b103a09c4345c45d1389174e1818017077600ec03984cd1c3a126c6c644cd82f6005c043863d027a010c3458514809301240434387870e0642131c5490ba6133413184110bda1ad466445ed88c61292154c41f0a66212c196822b04e214dc740426390020eec154881b0bda098c1308823094a3322411c107103f067c7058d8d0cee3872131c5ed0c6607dc40f8dad04c63b1240fc1071fca385a40dcda708d609cc40d8817023d0aa61dd818304c2208c047819f08ba207c25282a890470eb4410c0131775) (q (ReplayFast.packedGroup 6 0x78623b8075077603340fb826103c206340bbc5c50d7901d605e80cd00ea07dc0bb820704562aa41048e7a84573a2c104c6d10e7e40d2103c7f71d0d078673f8aa91d1d05de1048e8080eb02f4066822b00ea07840bb8073040d05de0c6860309ee425c22e8afb02ee436c2998431160507861dd841104c2176c0c686030c363a0474f8bd11d863b14748825b0da2251c551806905260bbc1788243049211742308751149a10d203ac22b017a01d414481e1040f06343018ea71d9a135c4c782070eea350a0f0c4f703c205dc1e2845d126614cc86d41e19d4a078484b42899d3e3b0c1448d3f03c20a4e252877e85133a7c13d898e845702f411582879d3e1c7c75a425b9d220a1c551422b88ee1a42104caa91d21078622e87250ff611520bbc1071c3502f602580bd0412078474680cd0f12012c303841104c216c418c8533065a05dc3668eae82ef176c02583af0b8a05dc2dd4209809602f475481e11d1a3a6c34d87f51d5d081e3c08cd0817b03340c681e100960f5c13085db0b8a02f40fbc7f5031902f60c683d7075e3a2c747878f0c06330c2dd80bd09a21dd426a898f1a6d078602581df019a012c12d81e1100620520f0c46515522b0473d40cd83ee033410380230606082475581e10b9e0db2104c0cd040e012c2004207819a0f2a0fbc4bf0642078606682fb019a0a520efc18d07f903361908a030199044e6ec85ef1bbd03360668113100a012c0ef8191113a13cc6e88a411b95077e44e8dc882270c8408980cd093a064407584f312a21e5c35f8f8907860fac7aa419186060b3c26981530d31044e1908112825f019446f8772822703340c88113025e08d4383804b075e35ec35f849f044a3df4168840519f9064609780cd009622740c88a031e4906462338446822703340c8804b02250646066804b1e9a04bc066889d009614bc788412f819a012c4028f6d093a1a2c2da823d1e3d044e11a8f50819b044c09780cd1be2008c181819103be08ac6fe41df8c661d947004191819a04bc18180231bce175c1b640cd864204bc0ef8191052603320efc321032204bc08980cd03c2119444e830303ee12947f281de83ef19fc24d81f683c33e14181846b094a3f9415b8cfe832304bc0f0819109390786097811303c2121c0118303040e08ac7b9420786a6227479041e1890e3daa097c1e1025e0334103872b0c660f6a103c1e1025e033408986331bf222746e5866b1a2e1bd464f828904490786097811303c2081c29b83030c6637bc44e8dc9107e0a7c6f542078412175c1034209825e041c44e8d9083c3121c6f2412f825e11dc31981e10412044c24e868b138108260978477064204bc27b811312a21e720f0c113113a1e7a097c321022604bc328868b1eda14dc083862e825f044c24e85d70ff23c7c3a28f2482270c84089812f09fa1962097c113019a0784104812f0527177424e412f893619ac6c080690922341473384bd0dce04bc7ca42098412044c319828389fa3cea104c1e10226033410484fd1e6d082633f846b060613f40fbc64f1fca082479a41e1940613f4089839f1e41077e68282091f1d06462eb85d51eed050619b805282270c845018113020e13f46c841138c66044c08384fd1c75044e089810709fa254427b8e3e8227280c328889d0f4d033619080cd0226376c3198f611eba22741c34113832203340898dd90e6e0c846ef41138c6603340c881f702821744011830303c2077c13581e308ee044c78941f7819a06440fb84771eb107de40584771ea9064606681f71bb618cc0c88f5d0ba2008c18182930506077c3f781e31ebe43e472241919ec206441c3c49b1e2906462358f61082201d450d8607138a09ac1c389f107520644679425386423d720fbc0cd0cea07dc3198de283ef07dc2e88023060605040f081df04a6371a0fbc4fd1b8e19ac689849103ee326c3798ddc8ceb18cc19080cd020e3924726846b138a126c1358e310672103232cca031b99193e79d80230606193c3f8902e8c9f33a47f98f348c5f0e9472a40cd819a121c6eb429f8ba2081a066c3210199094e13581e3022508ae2e8836c8283008c181825282271d0411540cd8ca23d243288f4d0ca2050406681130b961d141038f1e822705042e58748819b044c0a085cb00460c0c0f080cd03be0a7c0f183690c5d081e01189ba822705041818113040e1d1a0a0c65102823d347a387451e91050632884fd0282193c2488358828313f40a08f711e42284c67c414189fa041c0a0465584d609044f74651913a0e7a282c6d10a0918863f58b650896345a2eec5d50b963e5c32a8f928ba7112c372458b8d5e19d42c580c8897b1e047ae438788d612f41e08f531ec20fcc4e283871eb502b62a180ad10a5160668383ed1ebd07ce1f981f315d1020e128844b0105095e0f983f504ad1566011905e8aa709cc4234049809238622a4c5cb090914e60838e4e8a2729041e18ced07da3c62154c01f05522062266cb5f09a512161d78ade882b19042fd440186420ff60248eae87970634190c5d109390c36231896c85f701247604229848e08a2144c5b70939054679486cd1e49011602289c2818313bc17d406d80da0a2418189f1123a05442da83210181039e24380e6852b012450440e7803e039c14a42b784123e0a14ac06b03060c0c26687710939) (ReplayFast.packedGroup 6 0x44407e80d504c9061e16e875a822308d408882d9030d09966b78f5715520cbc6f0411381fa012c32b81130466150c039860304e1035607e8aa901aa003c48682f481ab1e3c1e783eb01aa1c1c6474113822603f4132823508620f5c1b282b7080a0e46007890c86cb3c747188f1705df1b441154265822603f413282b7001e243455482f484cb08d408982af01fa2aa4132800f121a344c05b8dd884cb2aa4025836505de099434342ef85de378c3428ddc86cb35ac6458d7085eb188432787071be50ade3c783cf07d603547d48cb88227195c07e804b075e16fc089854300e604bc138c4d1035a0b0c3c9811b08660274249421d84e218a2089c21d056e044c00782f507fa112c25042f585ea1e3c383898f09be32d217ac77b016e3d52089c5bf00560b4407e811305ea0e541c884df0a250bd632b85bf0cca1a9417a84a3121a11bc03f821307220afc49d83ce82270adc2df8365072a2aa44cf8d9d09be044a23ec6b91576238a17ac78f1c620ebc3738bbb0721087607e82b7043a003c17a847d0a5a137c3bd8d6c8a5b11f448782d105960bb47d28d6d0dce324223ecd250bb234a210ec2b701fa16fc1b284d509a214cc1ca821d1a22356c1d28d60872b0ebc5dd43658b7e1b6215bc657046a0adc08882d885eb355c69186e719110b662e285bf055e0b34165833705ee0694029864d05b217ec29686b8856f195c0c342af85c21dca0d2c1a5041a1dcc029421d81fa2aa44cf8d1a830f16fc01580fd043a044617080fd00960adc3c982af0dc61ae40c38111080d0abe2df83af0b8a16ec16e82e1051a14a41ca85f70bfa19340f182af00a50ade17084cf09e611f438581878b7e0ebc2e285bb072a17f40c381e3055f050c19b82b6843b16fc01582dd05c2012c17a8053041a19340db82d9043a40f435886e306ca18ec15784ad121a101a305c24b088a186483e86c308390c6649c8318830b06147e345ed883232f219ac053066a19fa2eccc850bda34ba1b5c6051641044600b811084cb0cb483e41118de2003c2df81a9042601fc170826502220b6411a836a8b3b110c2ee44e78e7a3952227c4d5131d09663688122825f180c59040fd81fa049603280110c620ce42c684e720de0964230836f00a503f61d7822501fa004482b8215075e2eec0978675058204942a1844e824b019426981ad024a05ac0ac444f8096113c1c844a3921e33ba227c4a3089d144e71a83d71b2112861dc83b509aa2c9c1f6851319cd113e7198f2719ca1aa4791439180963c442508f1281fb004410a80fd0c1601a42a181b1035a00ac227816b05ba0e442ce818e86030da433340fd875e089407e42f586021962177caa919350b0600885bf00560b7417a40fd802203f42df802b05c20b7433a82f48253018c0088128835b2374269414d8c12176207ec01101fa018c094c3af1f7d03f633a82c100220bbc26884cf0ae2019482b812f0a7a04a427f82cb059e018416e81ad029a03f22efc5df106e375a177c2c10096004410a84d50f261e5424682350dde228c34c8aa9022600e417746999552177e6eb8de90d2e3272160c675002200ac16e82e1042a014c0c781b70582177c26884cf20ae40940a68129059d177e3c990250bbe4102333c053031e082a207c5cd06021bac20745e59cae1794333467f85fe0b3a33ac2ff0cb30cdc167446f801e084c237807e8ca3003c1c9464f921a34622d2ce5f01c636722aece4f016e349a12dc48300f602cc12d826887ef1e7c795432f869214cc7f0412b8d5e171c2ae859b0b4604ac290845b065e0fdc219455d8aba06942d2462f9e46112c275450d8a1a16aa316c04d1c69181e71980051c75177626f83b88b63263c125810d010916ae19784d28b27013473045758c5a1292223c3eb088d156e71b8ce90dce3ce2078c4bd1aba32240788d22897b10644c78ce909b232ba250c3d71b8d04460db84a10222015a251c78f007233aa24ec46508ce3d32240cca10f02379a230c255036e0ad411b44558b2615c4240444988920bc40e144499b9a437c144c2891e41111e1f68cea886b263c68a44319e5a356c4af8f12880b373c22084a288033c4c2318f1887fb3c4c2f78f18851f0eac14743cb9e5642046f843a9831e06da177c2ef1be50a5e14b818101a10e7e1358297050a070c02981e309410e1e16881a886a717e43c185fc85e309c44d442ef8e42380a15bc1c503860bb4135837a853f1f1c6e742939ac209dc688428f80424132144c0051e6d04ae2d1812a850f175c2d5425b8b461122101c015040509261d68574820b0034082424380962fda104c18d1d5d07860738e8080eb02bc03a40e781ce033205ec5c5051d023e04780bd1b5a0784066804b1b5206341d782091b56180c1034209811e369c04780bd16ca36b20fbc5b1063214cc49c41e1811e07846d280bd1b5a012c0fb8da883c3023c6d980bd1b5a012c6d4818d075e1b440f08dab0c06369c2138d0d007e363418a8b211b5d078604780bd1b5a012c6d48db30da20ebc4bc8d0d1b4e22841128c94817b156c047c1e1017a023c1048e9084571a9c818810f0cc108263fa82fa811f02f40f080cd011d078603a8167052a0784002869083c314dc0838fcd1c1d01d605e80cd00ea07840c683bb0412104414342099d6a05dc13041bf8c0606fa103c1bf04c1))))) (q (q (q (ReplayFast.packedGroup 6 0xda01ec59b0a521b6c10d4037806e00bc04582e5059a0cb405284691f4e0abc7e382e5059a0d9c0028dfd08fe1d7424a8531012500de01786f1014a00dc045802f05ca170410a8003059a11a4196803d02023e9c7b9410185ca0b341968fa7014a360420c8d04807b0eb4097803d19f2379c7b8807b087613aa01ec60312aa096c6fd402f8202022c01e802e81ff078c0aa403d8b12004405280ff1cd2394401e80a502a500f63688069196e12943c083d108ba16d4301843b007a399c2998fa5135a0bb44038e6a81ff004407f80690ec503fe052801100d210441d6811b0b7e03fc21d813500224204052899f1f8237f209ac60300f6053207fc5dd076a16047ba402f811600bc007813500fb006c01d402f814a022c09a8005005e34ac39e8e66805f022c09a8101014a13b4216802f000a360c39e8f94805f00140de84df0bba0edc21d83e5026611fc238829d05e203fc0e18833005e323403e8226826b022c328813482a7038c5548d98829b42042404135814a04040a980a5029a04d429384191a0d054e6958cb7083239420a6cf750a4e35d209acd830dce323208dc0bf1f22341c01a8f748203022c01b8101022b00442164101806e004404580a51e92040405280e31552376a080c0a5002210441d68cf3006a3d6c2df90811f82376a01bc08b0ca202940458d6904962a8c7f58ddb04b63d7201ac3f303da2abc3428a830d2a0f4c2f98785078217a401b803504da12a42b4831708da0bcc3a587688117029404583f7022a022c080811b042a004409a862d1a4504d6083811b820217c404580a502020b9408a8d5d0886046c26a821b02921b3c10a800f1f8e0b3467482ed063e0d9c1a583d300a63cd410683d91429046e4c7811482030454045811b020204d471e8589085238ca09ac1070235040608d81150116041c71e81350201046e04580a5022a38dc7d48f38822b029404586a08227112c2d8408b81163f1c17680fd04821b4c50a40fd85ca0b6c166408b81fa044c00889cf011604545548d968117022c452811301fa022c083814d0236391a0a6c01107560534658801b1079046e2df80112102046a0a6caaf04de046e4e78d928227022c089811b02261ecc045411381fa022c0898107026a164c698413589ae0edc1f28537091e00947e590da8227022c08385371fc2349207ec08b01fa0044089813506fa04547278e61076e1c5c1f283ed1cba32d42df82132102274c6cb4135811603f43d98113914a00440838e410e42123c23b8e4908ba364c7e084950b6609ac1cf82f7138d03f604580fd0226046e1be8115131e34a208ac1070115044e04587b301fb03f40838101009a34c2080c53720ba10a469340fd820e392c05b8d248117022c2c480a501fa3e1c052815281fb029407e8f531cb6137c052898f1af903f605280fd1f52044a07ec0a50229022e05280fd0022022c7a98f6b1f0e396c26f86e7076e33fc1f283eb1f0616fc10989d30795022e052808b1ca2391473487211cce040473288a10652140c65b4101802202941f58fe51faa1cd422e8cb71b32018c00a8fd921160e7c16e8516811702940458f5f1eea040408d807f0482110415c411b814a046c7af4101814a0f1c7c8408b9f52022a05fc4df076e0e840888d02811702947a480bf002204d42df80a50e4242047ae8ddb00c60e7c0bd844d01160bfc157810100a502fe0528f49014a3d6c3908f5d0da208ac7b085cd017d03f605280fd1ea63e1c6be85271cb503f605280fd022734ac05b8e6881fb044c05280fd029a054e3058d82829b06a41688259029903f605280fd1ebe3dd408dc8a11a0d03f605280fd029a1774373811a829b029405b8d68826b16fc16e82110371044e05281351ca234ac0898e44826b029409a8f5f1eea360c3878f90826b02940a68135022905366bf859d1eb504d62ee83150237110c6ba41158c1635a2089c70f1cc904467b886e71eb503f6679859d191903567e08c92814b03f415780a506721a0c837871d02860bb40298255022a27ba052c2af01fa03540524103834a2852052c0a5009603f40818f111e3e1c1c6ac41038206003c48686f1014a012c07e811302222aa46f684df0ab9040e052804b01fa040c268853302363c4478f905d1ab1046e08184d10a660abc064821b014a03f4025811302363f347b7411b8096044c2ae84df02221a1c1968fb320fa35ca089cf471ace02dc7a74103814a012c07e84d502063c444c78d588207135405280fd020604460258aa9086a375a081c01d069205ec0818146814b0abc07e80a501ab150c03984d1058614d40ac854309a2134c119860300e6012c04e81271f8e06b43c9811b092610ca052c11301fa035409a81f90de20b941668111014a0abc07e80c9043613540a6898f1ab505363a987071ac1029678c8f130e62290427184f309a6054c0524111855e03f408980d5046a04d41728fc70b82044209acf1b1e621c1c6b140d580960ebc0de823501aa1704132814d05ca0b3419b832d042a1d740d281351429099606a80fd05ca17047e38235055e044608880c90b4d044617282cd066e17043788fc7042a0abc02585c5019227ac10d8053034a138c3268a150bf640f42038595095a1bbc31d40d581aa03f4089811104ca1dec7c542658bde1c1c6c541119eae1c847b340d58226) (ReplayFast.packedGroup 6 0x2f43c0808f0e2a0ee466784df195502f60c6808f00f610ec059855508b60ee42ca827b0cda02f2045c08b196901d64b58074802704ac0094075805e018c03a8125100200bc56088a5114211746648e15005e023c08980911a7d0496017818d011e06f41d78b65040e1e3c6638fbd025501d6017806300ea049475a802f0d21049601788a51d863ea470a407580c600bc0c6861b00ea023c11081bd075e1e3c5b28261198e176c38a8d3d077e112c0708fa2806f00dc7ad406380c600bc4b5808e80c725ac03141058b8e062a079c10501f21512031c02f00c63a7c072c02f15f5018e03180e481b70ebc30180b3090601ec0df84730a7e14ec0c986ad09c6133c2c380da80c725ac110802f024a04c4030c01d075e1c5403182c702f6051c28384ff00c203cc23c4131805e0ebc410812b80d60b1c1a4817b0a8205e408dc01500c203dc23c40e5813a039205ec0b3090601ec29d845b0966168c32580bd0dc5039611a896b075e039438a802f1d3a24341a485330a8214f420f845d012603dc021806109fe08fa072c02f1d4e08840928e9b198a1a14750811b003a05ec0a384f30a0e13fc1e183c507ca117405e864b04620392092c0791d35046e0178e9d1d4a34e4280839a822b004407885c1031e0ba4333411181d612c2084c5c105ce08440da4101831e082c14d40ff8aea1eec4fb40f980ca03bc00a848902fd03c61078fb881bf0b1402f40d5803a3eb205cc0631249029629984cc80fb01f4681408d80220ea2045c7151b2d01f67c881111cc900f617282cd1f8e17042d384750db6166c0ea4037820e391a017c02f024a00bc318802f006e24fc19c81ab13dd00de017833900e21a0c230858d067241bc38e84ba806b0ce4038815c805f00d4378803503f2022c084807d006a0b940fc802f014a00dc06f80d51f8e0b34176832d007a02341ff81071c7602e471f878b09821b32046cd59011a38ca01ec0351f8e0b9416685c10fca169c23a834b029200f40ea40d581be00dc01a807d05ca00bc0528f371aba03544c78f3b09aa0b3436f86f90435037e01780a50d41035617281f9014a33a479083ff030a3cd201bc02f014a00dc06a8107097a348a06ac02f0d3e00de01780a5006e33a203ec03505ca170404583ad037a04bc03e80110e0a06ec0d1825d10560e3415d407d814a00bc04580350b820eb4097800500fa3564672862f1e2101f630d807d01e21a7a03ecce9051200de6ae84191e2900d6045803700d200441d68fed005e029412f8037002201f406a80351c7a38c471d8caf1b22243c34b90df05a203fc71c40d5806e004404583ad1f8102e6691898f1c6100d6083808b006a01a400880a500fa00bc79b8f39037a05c4276825f1e2a243c16880b91e42075c4e78ce908920a74098869703c627a479a816506aa1b5a05ccf391c6e0c542ad81a91e6901f6017808b075a186c3018037002201a403e86071c621e047f68cae80fb041c017808b014a097c30d82891e723c541db83eb121e156c1c38f34806f0294017825f00fa00dc4c78d2280fb00bc34f8034806f041c01ac0a5005e357412f898f1e2900be01a8011042a022c0178115006900be045803500d200441d68fed011600bc01a807d020e0eb401b8011014a2aa405c8e5519660a2c2f290d90be60b440f181551ca502e606a83ed076e3f044244037806a022c008802f020e00da03ec08b006a00bc083807d00222aa405c828b1b2a1de41dc40b98c0601a41d6878101a901f60088037875a2aa47e08d92806b022c03e82e5006a00dc7e382cd05da0cb483e80051f4a34ba01ac03700fa0b942e0802f0116029410a8003001e0b3419680df006a02e407c8fa71ca903e67e382e5059a0cb4176907d1a5e203c6994035801e065401a8e551ca617cc4e5403588223e9c65d80351cd9037e1d68603025e11a412d8d951b2625546cd40b9801e000c095407d811602e4007807d0172022c01b80df01ba003c2088aa90b4a1cf468540df806e02e4007802f0116038c07c85bf1552037a07cc00f075a04bc84080df9b2636546cf87171b35037600780e2817300bc04580df006e10b405c80dd0236040426b80f91fd60ee422e860f0439046e39e8d2481bb00147248d9d1976037469741018e7a34c207cc4d7076e0ee41f2843b026502e623f8001000609a4049817b01721d8206fc03702020004001802f0116046c0a6814109ce04d40de8e4d0aee392424d81c7138a364c176845d02f6074406f80d304d20cdc07c829a829b05342738d26829b0c1c08f832d029a054c7d38e7282a7135c7d383b707da32ea0a6c577138d046e01780370116050408d8e410612395a08dc14104b6046c09ac3090bd9046e2658d92820300bc04583ad023604d42df80731f7e0b2c1768469020e040209ac02b023700bc168811b020e1dec09a41419a62349469386e9190904d67398e4909ae243c739411b85ba0b84017808b014a046c2d785bf02b62aa409a85df020e054c68541358b5e04d40a6814082b70b74170840f00a605340838aa91a1636540a9cc930832364a0a6c603016601ec24182850aaa1aac31c41358c0602cc03d84830cba155422d8595096a056c3918634823700dc045858f005e0eb409782492102177c6d08d9b08ae364a080cc9307a6366a01bc107005f022c01781f90212)) (q (ReplayFast.packedGroup 6 0x77423e8311051a16820c8c02f01c2023c0eb8191034e00bc04786e103ee327c5b28c9a832300bc047804b00620ebc0e885bd06d61b8464e8ca9194a1b7c64d84f1079e078c1f28173075e00c41b58ca50096327464f84630c4a1fe420a4031837206c4066816d03b2069c0da81ed05960b3c01881910d1e1e3c1db84df192506460dc81b103da0b3c066816d059600c40da8191193507b60dc8303036106d60dc81b103b2069c0258dd71bd207b417683051bde298427981b51152134a0f6c1d9034e03340b6804b05960b3c0188c9d0d5236520ecc0cd03a21d7c7e341b9809600bc04781b9072e37a20dcc1b9005e023c0ec8ddd03d607b20ecc02f011e0e5c0dc87f5017a380c3a981d883db00bc04788d714bd0766017808f072e37ca0e8c1bf0362012c0708dc91b8e02f40e841d78dc232620e8c1bf036203846e38b651b9506fe34e80cc837300bc04780e1072e373a0d3c1a71bda012c46d41a791b60ebc1dd8de1037e00bc6e18023016a069c0ff85a9001e381400583eb076e135426784ff07f2048421281d9048209ac11782271ba5069e0dc8ca6816b02d42ea81a6837f03346e18de1037e03846e941bf819a370c04783af047637dc3708707194e1c6468e41b987da38247f1878f1bfd06466ee8a8309e60642040c2d100c7012c0d88063005e023c368890f0dc2135426884cf0cc614cc279851914921b1c196835f059e0bb40408dd7078607140e385ff078a12641fd81e50c46249c3ac4081921e135426784d10a66292419682cf05da1b44363835f0cc6146437b84f30096018c017808f12b625f426e819d03360904127824d03ce02046ca83c3038e0f1424c826b0c4615b411b82390eaa019c3028b58810302046e4838907860d741e241b1809636ec0dc81b1011e36e43c78c970de2370c36881f71b6e109c3ba8d0e836308d46e281b9075e03ac2a181b10b76106c26986031b6e13cc1f18dc0837336e46de81b90a662e8426841b99f9a36f20dac32d059a0b3c16882ed20621b042fa41a784f2069a0d5c30306620b8416441a386460c9c0dc419992b638920c9c7b919d1062e0d98ef6830b3b540bfc1071c3d01b603680cc82e3039c73c4075805e01d47064165820e38b2038c1071c5d0106020807102ca16d4070823d1e29059602080710fea054e070869e81ab038478e4071808217142da80d500e2038411e8f3480e3059402081eb0b9e03540a985af02e201c42a8876f07d63c82038c5b500e105c62da81711aea03840d58f2082e307ac2d783eb0aa1059606a8041005e16dc047816504c6010401785c501aa3afc04785cf1d5616d40b8806f12a905c63878eb482cb173406a8041005e3b142e28ebf0b9e3aac3428cc881ab0354020802f0b9a16d40b280e1047a3a620b2c0d5008217340b2810701c238fa0b2c04101aa17342e285b502ca01c6038819882cb041c73840d58b8a173c02080d50ff2059403183971e45059601780631d1903562e2804109ee2ab4070810702fd010602081070ba2388402081070b9e17447118041020e17142e88e290082041c2e685d11c5e0fac7f180418ba2173c7768ee10b8a3c041f58bf517e2173478381530cae16dc0208ef702ca35341e18fe50fd60edc27a84f908ca10fc21e8dbf0ed6035438a84e103c2043c23d41659dee3b843878f00808317442e78eed0b8a16d40208f0082a7173c2e685c50ba216dc0a9817102ca064c0c581851cca394c3748cb908521dd472e4185805e061426b87170d2e038465987191c65064e01785c50b6a064c0d181071d86038479c81ab80ce06620d1c1071f21064e26f8193129e00bc2e2855e8327137c01785cf0b9a16dc0c9808f020e1a5c38a8cc88327041c0d141658b8a17442e78171005e05920b8ca0702b605c47e281070355054e2e785c50ba2054c0178a0702ce064c71181ab913e38a20c9c5d10b8a173c0a98167005e281c08381719dda227c7804167805e056a0a9c16702a605c4083819309be173c2e281ab1d7e227c75541ab8b9e17342e281a30fea038479a41a389be265444f8f768327041c7618d830cd61fd479c41718b9e17342e28171031739bc72b8e7708ae39a20b8c5cf0b9a17140b88e65030b38547358e5103d61a9c1f585e882e3173c2e284d702e2384444f8e1682e317140b88d2d0b8a19ac0bfc7f51c7105c62e7871107d6349c33587f51c65059e0a985c502cb059470783971c8d059626d81530b8a041c74f87291eb5054e2e8815302b738840838ee082a717442e285cd0b9e05540a985d10b9e05540ad8163820e3c120adc5c50ba2041c18a8f0082ab3f1477641539c4e38a422b8e2e829b041c780414999a61e3c767414784a214220a0c107195903864b580e081cb041c65c40e180c60384072800502810396017800500960bea070c0e101ca0506017829481cb0384017808f00c613ec1f280e50792170c70940e581ca0386017806300960bec031804b005e3ad404784fb07ca0f2474f40838896038404141358f9e3652099c0ef1475018e4b58075005e018c755812b805e059a031c02f00ea023c031809d005e2d94754412582c6138203ac96b00e9044e4b1903881b7108406d40bd80e6150c26984d109e6135416f4075805e01d420883ad00c606f40c682610c06081c047818d00f610ec301806f075a) (q (ReplayFast.packedGroup 6 0x89204bc1991df902560c580918f1e336202ccedf00963bac26f805905a20b5c73f86e7076e33641f581a91df1016612c8ede80af002438a4051801a0024005404f88823bda004c00d00ee00a42d98007075e064404b8195005e002410781a30a3603c428b8057012a02642768a07064a1ed43d887dd0f8a1f8c2a7851d021604ba004c5b30b72025c08e802f075e0644004800d005202440288115011a063c33381b50172084c0dd833b07160d3c35b84ed140e028c3e687d30f921f8c027835b054a1d3c3d8405182fa02441d783ab019e02c402c8097005e0ebc0c880910156018c2d985b9023a001c1d583ad0b6e003417f863d0c3a021c2be81b700a2145404c859109d20b3c0cd863f027e05143ea87db07621f82058c0910156191417f863c80b3025c01783af032202440558063075600242dc83ad0b6e016431e836f06e60d9c05882a30c6e12bc246857302bd02c61d585b9075a16dc31f80b080b30244003800d018e04f42908058818f191404b802f075e064403183ab001216e41d685b70a2a15c40af819b0af602c60a287cb0f4a02c43e040ab81de0604068863d01f214940434091800e002405580ef01220a5c05cc0970b6600340c78667017206ea048c0ab012203cc1d683ab0156024427780ef015e16cc2dc8097023a00bc1d78191001a01dc13580c7020203441bb83690c7a122c06b8497095612bc4e981d304260904074811b02ae0fac1138ece82af089c768411b844e3b5a074c7d70f461f643e887bd056215bc07441018b6616e404b811d075e064408040ab8b6616e404b811d005e0ebc0c883ab075a018c05582a3053a051408d87cb02d211dc0cb40ab812e0ebc2d98009075a16dc006815703720454046818f0cce06d410981bb069e06c422a827d015506e61d585b9075a16dc18586eb0d4618fc31b857b0f0d06d604b85b3001a063c21786668363055c04b85b3001200340d8818f0cce06ec1a7815c83630c2c375817d06f5055e04b83af032216cc2dc811d001216dc1c5819b0cce0ddc1ba830b0d4614440af83af00120eb42a2816b02ad066e2d985b9012e04741d7819107160c02067c373019e18f409e8648819f0de41b98086818f0eac00483ad06ea031c067857f0fbe09fc24640f387560eb407982a2832f102c778416986a23bea0a2c1451dd6119c778414588d6119477d413f853a0eac1d682a300c63b7c2b5849d0f9504ce0c68e7c81f30ebc00383ab0012034c31e85790a2902e61a780b881a3001c004836f06e2034204bc09701f20ebc0c883ad0315046e1d783ab075a0a8c19e87ca81f303e41d78191012e018c04785b9047a25ac1d783ab032e3b5204bc0f9011e16e411e83af07560eb407080970236372c6e48dcd1b8e1cac3f28dd482370b2c07085b9047a0ebc1d58133023616e411e82cb026605142dc823d05961c7c099c2ed01c20ebc1d585b3075a16dc7958f1f072e3cb41838f3309ee1c0a04bc0e101f2023c04b85b9047a0ebc1d583ad0b6e0b44099845d027e05a47958f131e3e11ac1cb8f2f1e5a18fc31c864d11f63cc417183730cb105a62328145875e03841d58f210a6e3f34788413f81c20ebc1d68dcb1b9a22946e341338b7208f407080f9075e0eac1d681331b9637242638dcc826703e42dc823d01c20b4404783af075616cc1d685b702663cac7898f1f1fca3cb40cd83c1212e078c1f28f330f3617f436a83310cf104ce09980e10b7208f41d783ab0e3e03ea099c0e10b7208f41d783ab02373c4423b8f1481f71e9c79040f9812e03ce0048132814f3b8477683eb1e01025e2dc823d075e064400483ad012e029c1ce8299053603cc8318097075e06442dc823d073a0a6414d80f90e3a00240b58145023604fc101831d144d029e04b85b9047a0ebc0c8800d014e0a64029833102d20e6405c40a7800e00241d6800d056a03ec159805b014e4094259856108a1065e23b8ed0832316cc2db827901cd04ee1d5802f1156336a097c313144a04ec1c181f48107033436e86330606121c48880cd004616b434e81a7010632846cc86e71bb5020e1ed84f7020e324c5418d9a81030c0c143406383621ff201fc403019900c611a803f0062064404081b1005e06d4155403f807e06d40d38031032202040d8802f01c20ebc03186e5044a147a031c4411b8d00fe0da81a70062064404081b101c2018c01f81f71b8d00fe031803f036a069c0188191010206c401780e103ee344428f85d280c700fc0318031032202040d8802f011e00a42ed8d171bb201a61288082807f018c0188191010206c4070802f036a0ebc0348dcb1bea0dac01f8dd880d3018c0da81a70062064404081b101c201a40fb8dd080d306440188069010206c4070802f036a069c1d78603025e0e8c01f85330632371a031c0310322020403181b0810316a40664063836a069c0de802f0102023c16582ed038a071c0da81a701020b3419680630da2065c364861f0c2906d60c881d10de2023c0da81b903ae345c0ecc2510397072c0ce41d7875e00c42de81d106d6075c5b28dde83af012c0eb85ef1bad075e1d780310b7a07441b5804b036a06e421182a3054e1c1c68a8d1f08c61b7c2208a8c837306441d7871903a106d60e883af006216f41b58384832306d40c881b0836b00c402580cd02da07642e582010b7e) (ReplayFast.packedGroup 6 0x3a3c04c80491ab504be009871f0061047e19080e100c32d940484013875e2eec0308012821f39ec0708e8a821302a4025809101a203843d740ff84a2129a07ec04b097e03bc06d8edd01f31c1c6a440bb8152012c048826101c20e5c79640a9804a41bc17680bb14be0b440ce80a88183297c83782d105da067405dc655038d02a6012802f0096026e3fa81de8117015c018406d9216009202acad919e50126128898f021e0672010c1070037008400d80bb004a00bc02480551cba397c11e80fd196a022c727806d033e398a045c2ad071e072a036c0250cee203c6cb82ed0012161202ac339013600940de834105421032016c5c705f21acc215402180da02ec012802f1cca067c0368e6b00da009401780491cce006c72d80bb1cca03f465b809b1b3209dc33b89c51212394200dc06d017600940178049082200840168e651cce39ac00d8e5108c6271413582771b3212540bd80c11085006e2e48e4501fa32dc00d80f9011500b605480250176008402a802f009200b439b8e4081530154012802f009202ec0108025005a391c32d86e1196100b60128537074a41740168da11a66015c3708cbe805b14dc82e83a50e6e00b40548d271a5a196c64240a980ce1c4c02b8cb319721104386884e805b0094366832d0dfe00b417689fc80ab00940178049017639b402a8e550cb6047a02ac0211cea1cac724402180da00940108e671c92015472a8477009a367469780ff00ae32ea010c0210e6e01b40108e4508c612943238cb7001234aa010c02500da02ec01780490042399472885c70dc232dc00d80f91c8a022e3ab8d2a804300940178049011602ec29b83a5015200846ca85371c8241743708d2700ae32ca010c5c7004a00bc024865b0dc232c4649871100420f7a054c537074a02a2045c08b00da02ec012802f009239947288e690b8e1abc0a78cb7085607a47f8408b817614dc1d2808b0153394c0548d9a811714dc01283a5005e01240458e411b26392c32d80211962275c084408b81160f8472b408b8a6e0e940d080a9034d01b6045806d025e009402580bb026a39b472a8cbb1ce639d42e381cd0b7a1abc27986bb085504d6045823b00da012c05d8135027e394c72b898b1cb2393c5d0858a827f022c11d806d017604fc72e8e610a1a398a09fc753026b022c11d806d009602ec7238e411c96390c7268be30b55022e11d806d025e009402580bb005e012409a808b02ae3902045c04b011632cc72787070012349a045c3af004a19dc3a9897f1cc2022c694838f0896263c0ce87010c3104d60258e551c92051465d406d825e012c09f8e551c8201b40fb8e4e80db012c01283af0e0e349c09a806d1fd104fe09f8e4903ee055e2f78e42828b051472f413f825e04fc65d814503ee397a0a2c3d70e0e367402b8d2e827f00940178049025e07dc09e8753196a0024694413d84a2112c4c7819d0cbe1862097c025005e1b84024411f8dc232ea07ec6e1004903e60338050817700940178397009101b613b8467017618ac247856f06c205d438d8732809f28bc27289b6804b009402785970606167c07e404f80da0096027802509fa02443fa81070e6e38aa027c11f1dc2047c07c8d4d00ce009411e804f0b720f443a68cda81f3047c07c81d903c103e609780f9023e3b840278139940a0ee207cc09709fa024429b802505a62b4a012c0250271013e08f84fd009d009601284fd027203e404887f90ed904e60aa811f847a05bc031804b023e3b7427e80910c0a1a6c778412f85ca297a08fc16f09fa02e4048411d80ae355208dc78f19590456271867b0a46133a085c44b1a9101d61dd80748213012c1ff41038422069205ac0b5019904060178090810700c404140a587da02947e640fd830e0cd207cc04b02b503ce755802f1dd903c6166813909a1032e032815f02ba1c8c0b581ad140e13b4565400b9dd2088430d86df01e2092c6a385f10022025c36886c90d8e0cb4111853300ca057c0ae872306ae1fb4500800b01960a72078cee90dbe03f404b86d1159e018c36487b70d8d036e71180f101e608ec06d8ed11292025a079cef106663bd44b581731da103c60488b651db903be0f0804b1cf903a61208ace81af042419b81030429034604880e11e3d033e64383d11a8d031e3708ce2815b0cb436786ca8147062406640978146012c77983af1dce025c74380ad19be003c48682250726018c6a9809108862912056c04b1de63b9c0568063013a228404840ad80963bcc77380c7015a0242063c04b1de63b9c23284a481730f5c0314097812e25ac76d40ab80ae018a04ac0971db602544b58e86812b05947828ee70156024404a80b1813a018a055c1651e0a012c77980ab0022191c6a940ab812a018c0b283951e09025605180971db6025404880b1065a14bc05540b1812e269c76d4095812e3b6c4d3832d00e6150c0d68919012900260048718812f025c779804b0145025e04b8ee68157047c7874097812e02443fa84391e19028e0b28f04812f38b411d8162812b0cb433840918122016473f40919dbe06cc04a8ef680b3062c0258eeb00b23b7c77e86f10121016602c8e24812b012c775809500723be204ac095075e089404b85bd046a3bfc1d783bb1a9619ac769823d06d605bc4dc82a30dda0a9c1d3842300c611ac54640998012)))) (q (q (ReplayFast.packedGroup 6 0x3b3c0098d4480ef00f477280131aa1013e0a4803c80070b941668215000617c41a3804f0a8604dc269812702b1014e02980eb0a8601dc0e784d280a7006418d820d00e60abc2a180530286030a03bc0190b7e012c2fe85f906a60a3425c807f080d01ae05182dd03b500f601e803f8d7e006201ec0a9009600f47928ed1005e3a341998f290dc2339401f82ed0f163fa42798dc909a6015c2998359126e053a01fc333007a012c0548ed1005e3a347948f250dbe0b3c165832d05a2053c364853309a21354097819d0c220ee201ec04b007a0384778403d807a012c19980e11dea1b7c01f80950da226b43648533065a03c4065403f897e17c4035403d807a03840258d4904962b3c058403d81c2012c0488d49049611145638226803302d403b803d0032012c31980db01423de47c080cd0be23dfc295803f1ca90336066820900ae284c67d40a180ee00f4050868b0061036e0258077016a00f400c83af1e96036c01881171406077a06dc04b0c66036a05ac077007a006402580a1006218cc05a8f4b01b73d341028f50816b012c03b8633007a00640508031016a35dc6bc82051af502d60258077007a006405080b50496112c0df86e51efd02d605080310aa600f2050c08900ef00f40708019009604bc7778ef10c8601dc6a4810b0496185a03bc04b01c201dc06d81291cf901de02580e11de200c403b85f1012a269c19682cd0da20b440918e2280ef12fc035c96b01dd00f600c804b01523c94791803d006201ac768840b005e0dfc047406b807a0064054804b1e223c8c79280cd00d6356422581bf0a0a3c9a035c0a9009618cc7948f110be23c9c71986d1007f1a9c287403d8032012c0548f231e220d141d7803d1ab2015c672803f1da2045c12b8e8c807f02a40258f2319ca0fd42f3403d803202a40258f2300ee00f4768802f1d1a0d644b0403d809600640548f1108963c8c1ea84eb1d1a1b746724019807a02d4050803f003201ac018827308d604b2050c03d0113007c076403d807e00640358089007a01e6199800a807b00640c68247007e022401e818d101a412c3218e28807b00fc00c806b0152028403c802f012e3b8c01e845900c500f637882af08a600f2050c96b003102260708018807f00640358f63007e01764b5818c807f00fc3198f6900ba35b42f88f6705de392202ec03f137e41f201fc0e11dc90066054811500f200bc050806b075e3c647678643028e371c23586331e3a04fc52389510c52006400781ff007e0f94135822d00ba151c312805b06561a0404482bd10622ada0a3c0a91e3202a41d7802f1d9e045c6ab830d1e26270c0078ce3150613cc3394115814201ac0ca8115019a02a41d78f1903e6087c0a3809d1e2504561cb80a91d9d02860548f1700d702a40258013007201ac0508f3d022a3b5c017818d02b63cb40ab829d1b9e09dc0ae877519d50576017802903d20fb42048219122d055e05080390152004c1d7815682b702a41d784410e3e0f4414f4115807202a40508f3d00d6004c1d78115019a055e3c787c6822b02a41d781171b9e04547968491088e291a08ac0a9075e045c38f8dce814301ac01c80e1022a3c24050812588720242050c78f19ba015c031849b01423c2a08ac1151406063208ac11500d701ac00980390152357c07086331a9d01ae01c80131b1201ac6c2878f191e02a46af80e10de2353c0c68627048e1b7c3cc86fa80d7004c01c8d850152357c6c3849b0dbe1b4468c86c70d9214cc196806b0ce104561d780110ab1004e08a824b0ba6004a08ac1250a8614cc009844b015204540ab802f0e0e04f47474157883a024208ac1250a86004c225807701521fac383813d02ae04542d48e8e824b113c268401388962cc422583b5024a112c05483ed07d6004c367815b1e7e33bc30c824104a201fc74b415b80261b3c1f583ed07ca049422580a90c320904128859902b610440ae8ceb1d2600bc1878ed682bb02a40ae81030c11057605483af02b9056e22586cf0c26190430c82510482134405483af02ae056c0aec5bb0a92171403c802f00fe334a0adc1570aae16d42fb86690599004e092801309a202a4299854320ba3cc2009c3eb07da02a4268853320ba055c2de867d05a2056c2a18ce712fa004a0adc5bd0cfa0b44054861b12fa086c03c40138152004c01785a902063b620abc0a90a863cb2092c44b049602144c784bf084e0d0c22583b507d204342a58124823b04746704149815205220a8c3cf08020f020a7c0a900960542076c14f093e0c0c0c1817b13f6099c076414f866e405a05ac2a901690366054804b19ca38cc79381e921f101d603a8e0a8003000c00080d88237012c08d8e22828b000c1c0408d83f6023209fcf191012338a09ac46b1fe633dc1399032823f0a041488052822f007c7d6409f858e05e424a8a3d013e105a009c0a900f2004c04741158152012c78f8d5b0832339a081c235023e17047e382e5059a045408185a708ea0752081c11f0de208d417282cd0b8204547e382ff0eba012c2e282150be23f1c2e082af0206035c0298117057e17ec20384ad0b2a159c31d411f8642047c09a80a91d9e25ac08741358642047c09780a901c23c4c1eb8013006104be054804b1e22038476e411f81520c84025811f16ca034208fc0a90642047c09781091c6a) (ReplayFast.packedGroup 6 0x39c4e1800f005632dc67c8cf3062a1a74683402b8006039c00781950fe6006422b8ad88053000c0c9401d803a13f40018e39020e3cd200fc0251dad00760708249000600740a68e28803b000c073800f0ac632e200cc107197d002e009802f001638343708caf0a6e4174691806500a2015c3d68ff51b21004e718800b1c3e004c39c8e3c8027000c34e80e6801738dc001c0a90006186c00c801f005a00ac019801300620f5c01e8039033a13c41e782d103ca079c1f382cb05da071c13a800b0052007479882d50da21d4430a400b805a006400983d7032a002c0018803017500e601e802b015200e40148f16807b006400f803112c100e60018803002600b400c83d7006200ac054803920963cc201cc02b015238d2018c01904a2004c015802d000602a4018809910060f5c6ad4031802600ac00f802d0032000c05488030dc20f5c6734013802600c2016c019005602a40258f11003e1b841cb8ce51e4600a4793813d1ab22d943ba8f1e8053000c0bb8102803f00ac001801f0b8a006400580a91d9e00a43018485012e256c70f40298152002c767801300c6012c768871f0121007e005801f015200ac767401f803e00a2015c96b003100a600c800b0152012c4b58ed0803f002c00c80a9007225ac76b40198006004c047802f001600644018090803300640058013011e00bc05c40198016004c047802f0096388c76e8019012e137c00e8fb30121007640180028033004c04780030206180c0884013813a004c00f801d005e00640548d37065e3a3a009c09d0056007c00c80a90026355c78d834d1e25004e014801f003202a40098b651ab500ae00e80190262000a014c0030052200c08140298096007c00c80a9003a00bc1ac8f27209638ca00fc0e1003b002c0548019003e0074087896b0051007600e801f0016000c054804b002603f440180d0803b0064014800b003e000c6a38d3516ca0244059807b00de120c29d843b08b612dc1ee83b909aa133c00e812701a500a600580a9009601fc768401f8722002c0018029003e0242014c00b000610440818097003202a40148ecf016e351a014c00b009603e400580528033027402b80030152040c094802b01c200a400c8f1b0f1e33ba00cc003020602a40708029001600f4016801900e900f605480e10016031c087402d81521e3c4ad8cc28057027409480570016024407e802b001602440168cc1014a39ea016c0030206002c04b80a912b625ac767402b8016046c71040298152012c06c8e8c803f150c05940198152005e3708cae80170c84001c01900060b3c165800b0b9601aa005c00b0152007c00b80e1012a016c02f8ce2802f00f400182cb002e0b940c6800b003e02441ee808a802f007c027803d01c201742f78016801702a400f860900060b3c13382cb00320ebc005802d020a160c1754017815200fc798400b803e00f40148091001601dc02b802a801700a400b8003059e0cb401e8059001608a40c64059807a007c0924017803e00a40488017007900a6025800304ce032400f803d015200bc0c68059005200c414e82a304ee11ac4f2803d08d6000c16582d1033a1834314402980b20384054802f007a00a41d7805700c2087c200896d1e25018601e818d00060b2c16880a9033a1d4c07f405981c202a401e8f2f1e321c1c1eb8058803f00f4054801f01c2018405e8f1880c3007c03080950032000c1678105013a00c403c803d08d609dc07080a9138a3c7400987751ac90256017803d0dc2063203cc0e1015200f405e8ce280c3007c199803f007a038402e802f031a02a400182cf065a3d1437086cd19de14cc33b8775069200c202ec0a9007e3d0a00fc01f009f025c01fc00305960b44167832d121e2dac524401f8152007c76c800305960b4402e803c803f007c00182cf065a269c01e801f00060b2c168804f007e01e400f403f80c6007c01e800305960b44167832d0f1e00fc36f86c90da2025c02ec2e5009f3ec40c6403f80060b2c16882cf007a0064009811d0b8e10ac08286a51422025a00fc04f00fe00f2006c01f0b59000e054800305da071c006803f00ba02742b5405d807a02f40064003801a00f401f800300fe013e3ba804e800700f4001805c801b00f4001818d007e0034030809112d6022e01e80a91d9e22846694061801a00f4001818d007e02a4070805b018e017e070803d01521e3c3a98cec80b702a407081091e2501660458d60801b00fc0068091007a016403180570129016601e803f000600340488017031a01842f58ee4802f02a4767807f0e3e02aa006c0a901c200f400683e502a1003602c803d00be0bb40e281e3038e09ac00b805b0aca003405480e1013e3c4c0098d5a813f0f5c04f803080b7017c17681c7007e0ebc08c8121099e134c33782cd218209ac070803d0152028202cc019015200f4304805f090a0bb407081c503c6071c135803f0c0201641628119002e016c050c00d028a15ac009829280bf00f417681c503c60284199801905ee11f405186010aca017c00688bd01ea03dc32940a187ca0a341e184f30dc5016606f860080570f5c0184003803216fc001801100560b8417f82c0800700fc001802f01420162051c1210189028601e809580ee401c5764053a00e004c0674003803216fc02982e5059a000c06b407f8152)) (q (ReplayFast.packedGroup 6 0xedc01780990b1232b41f68008803700bc08383b90896348200bc003001e00bc26a8a05098a0b9410d80ad0599004e001802f002601340838d210022005c10a8a04802f041c017804d0a6e123c69084c9076e16241de80088027000c0178013140e3eca009c003001600bc2f8860b1a99003e00180e70a160036070800b80160034012802f0136000c012802f011e011c01082fa801b0304012400b8026003c10a8013005e00340058009001e007400b844707da07046694017802600bc00580090056007438880970c663f8c7a240138016002400e800d002e330c1f6802b00263f8c74c4013802e023c229800d8006002c004802b002e0034073810700e9003601786dd001e00ac1c980128017002c0068027001e00ea006c01b005e003200dc00f002e0a3c047400f8056005c10b800f003200bc0bf802a801f00ac00b801b00561ea4001801702e2003c00f8003001e00a434e825e8053007434b8028803f00ac00e801f1c3e334c26c8696801700ac083800a8057000c00e80171d2200bc76a80190dba1a7479a8ce904be1a5a00ec0030d41006e0178216802f005c0018f15003635740248e368037000c00b801d013233a200bc1071c62002c00d8016801738d40058e30803b000c0ca80e70dc2005200bc003032a039c00a8107002d006e08387751a46263c1ea844b04a225f430c84d512ba38e416886cf0765004e0488025020e004a00ac003004a25ac0c2400d800600940c2400980120384001800d01ce0552003c5b70b66001c00a82fd06d900560b681c905c20232006c015020e0034017869d1c450056001800d005e0052006c003001a3dd400d802f1dda18cc7bb86d1003a3dc4353866109be3d2200ec003005e0064776401b80063944006c10700360074720800d19661a5c729401d820e395c08384d71c81006e0178fc50033008c18185ac802b1a7477640098006002407d400d8006002400680030032000c0aa400d81c203ea004c003001200740018411001200940de80f30dc241bc00a87f505da379c7f48f728013003400487bf004a0034095806700da1814010400d801a006c81184fd009a14e200dc0030036007627e8f6a8037000c6ba800d0006110c01281bd01e61074299803502c225c2006c0030d250006001800d004a00ac073800119ae3b4473e80570cd63522000c003003600ac0738001001a024400e802d023a1c3c774402d8006039c019402b80360074006800101120244016802b0de2025c01980250e2e00c2019c45715a500b6000800d0112024400e8cd700ae00f200dc02d003600040068091006600b402b801d007a1bc401c403d9a92013476e4033800600b402b800d004a039c0198ed11a9219ac73e4039812e10a4569403380060074073800d005a015c00080331a6a000c0738e7b009a0242019c001001a02440168057015e0094803896b15da3b3c0348d44805b000c00e800d005a039c0a0402d803a003400081830122335c015ccd50852025c01c8214803b000c0068001003a060c66d401d8006015c012801b01223b546a68ee1088600740f08245010a0ee40868e26803b000c77086f10271006e00180198dba039a006c003000200bc070800d003233a474880571e2a000c6ae8f2b0092002a00cc00d000200560018019002a33cc00180571ad23d24222833900061cec5768f5c8033000c00a801919f2015c6ba8443083a14cc4a04019802a0ce439d80190872000c68280571b0100663a1905c802b000c0178cff1d6a015c7a98e5b000601246be400d8002003408383390e76006a006c0e102a61e7c070810700150006000800d002a038400c80e109fa1e8200cc0030505005600180151e0e00cc6844015802a037400c40158006039c038400d803a000400a802b005a0034083800301ce13dc037803d012e3fbc21d83c521b611744d0403d8006039c0bb8133195a009402b8e1f0cd63482006c02b001a092401cc107001e32b2006c4f7008a16a400682ed020e1e2c65d402d800600e40168cda8073000c012805701c6003c07381e11daa19ac6a6402b800600ac7768cf9006716a4073402b800600ac66b802d81ce0c0c006402b8006038c00780e71f8900560708015005613f43d3402b800613f479040158006038401584fd19d2038c016800301c6005422e8483078a3cdc27989c5047e05ec1358144805713f401580e309ee0f1422e802d82f61254049826b0086071c1768086805703843dc401d803a0384015800309fa3c52015c4fd02a500760018025003a015c071800f01ce39ec767866b1a8d0076001805480030074015802d000200cc67080e109fa33c2019c41104c200cc07081eb007a000c01c84fd19d100f627e8ce4807313dc0e181af078900ce66b800319b613dc0128cd3160a2c247f183c507de0fc41238855033a07bc0f885e10bc6185c30a868d0d120cfc2a683628003000c00e802b082200b4130805701c613f4000803300723c1c0708f3a807300740158411005a098402b80e3000213f4019803907d600f42e18e2e807b03842e18e3e80733bd40708f2880670e5c00180331dda257c6a6403388ae3f12000c4fd0062000c01980e11dba00047704033800613f478880011e2900c606a8ee8800313dc569837f078a09ac22e817b000100b606e8003005e050466d402b8006) (q (ReplayFast.packedGroup 3 0x1c1f583ed01ca01f2003c00300120edc1e183c1098611ac73380bf1f2900060058005001e0c0c0b68001079a09ac08f82e113060b22000c005001e004418180070c66000c0048fc700020fb41db84190225001e00381168023003c002800b00321b74009861b0022020400481350306020a009c00304a6041c1908e488023000c01b4005800a003c0018166800b003c00b800b000600bc00280111a9a263c83e8a05065a4162002c003002604040178215140e025c71383b70d8a000c01d8073005e001466d813b0352029a002c003001600bc34b86e71e0200242df8005048606ec0748f02802f003c00b801b020e) (ReplayFast.packedGroup 2 0x1a000c00a80008007001400180e6800b0654000c00506060004008800f000a1b74004802303fa001c0058436800f00241008fc70dba0c84003400b8bae06ac0a5400988be000c00480410eed002636e8fc70826001e00180090106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34309 : (runProg 6 (evenMask 217) (s34309,get4 s34309 0) p34309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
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
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h77 h89 h98 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u54 (R u49 Z2686 49) 54) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34309 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5586,Z1019,Z1019⟩,⟨Z1854,Z6444,Z1854,Z1854⟩,⟨Z2680,Z7156,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4931,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1180,Z5787,Z1180,Z1180⟩,⟨Z2018,Z6696,Z2018,Z2018⟩,⟨Z3005,Z7494,Z3005,Z3005⟩⟩,⟨⟨Z403,Z5259,Z403,Z403⟩,⟨(R u89 Z1399 89),(R Z5962 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2223,Z6857,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7612,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u75 Z767 75),Z5453,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1630 32),Z6138,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),Z7018,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3828,Z7792,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4782,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5692,Z1042,Z1042⟩,⟨Z1899,Z6478,Z1899,Z1899⟩,⟨Z2797,(R (R Z7217 u74 74) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z293,Z5025,Z293,Z293⟩,⟨Z1199,Z5812,Z1199,Z1199⟩,⟨(R u48 Z2044 48),Z6741,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3049 u121 121),(R Z7525 u98 98),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 Z548 75),Z5337,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1450 96),Z6008,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z6904 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3436,Z7653,Z3436,Z3436⟩⟩,⟨⟨Z921,Z5494,Z921,Z921⟩,⟨(R u96 Z1654 96),(R Z6188 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R Z7051 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3984⟩⟩,⟨⟨⟨Z177,Z4862,Z177,Z177⟩,⟨Z1095,Z5738,Z1095,Z1095⟩,⟨(R u54 Z1930 54),(R Z6560 u98 98),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2840,(R (R Z7248 u74 74) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z332,Z5069,Z332,Z332⟩,⟨(R u96 Z1244 96),Z5837,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6793,Z2084,Z2084⟩,⟨(R u61 Z3109 61),Z7548,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R Z617 u74 74),Z5378,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6061 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2334 77),Z6955,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3528,Z7676,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5526,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6353,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4224⟩⟩,⟨⟨⟨Z193,Z4911,Z193,Z193⟩,⟨(R Z1143 u118 118),Z5762,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1984,Z6608,Z1984,Z1984⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7269 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z357,Z5189,Z357,Z357⟩,⟨(R u89 Z1338 89),Z5866,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2159,Z6816,Z2159,Z2159⟩,⟨(R u61 Z3223 61),(R Z7590 u98 98),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨Z671,Z5410,Z671,Z671⟩,⟨(R u32 Z1578 32),Z6096,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z6978,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3660,(R Z7752 u98 98),Z3660,Z3660⟩⟩,⟨⟨(R Z988 u81 81),Z5562,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨Z2647,(R Z7134 u98 98),Z2647,Z2647⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5624,Z1025,Z1025⟩,⟨(R Z1867 u98 98),Z6457,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2731 u118 118) u125 125),Z7170,(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨Z276,Z4936,Z276,Z276⟩,⟨Z1186,Z5793,Z1186,Z1186⟩,⟨Z2023,Z6719,Z2023,Z2023⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7499,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),Z5283,(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25)⟩,⟨(R u75 Z1403 75),Z5979,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2229,Z6867,Z2229,Z2229⟩,⟨Z3337,Z7619,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5467,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6144,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z7025,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3832,Z7804,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,Z4807,Z141,Z141⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5702,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1906,Z6488,Z1906,Z1906⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7221 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z297,Z5053,Z297,Z297⟩,⟨(R u32 Z1210 32),Z5816,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6746,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,Z7531,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z558 75),Z5360,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1457 96),Z6024,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R Z6909 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,Z7658,Z3452,Z3452⟩⟩,⟨⟨Z925,Z5499,Z925,Z925⟩,⟨(R u96 Z1658 96),(R Z6204 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z7086,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4056⟩⟩,⟨⟨⟨Z181,Z4874,Z181,Z181⟩,⟨(R u54 Z1104 54),Z5742,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u54 Z1941 54),Z6572,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2865,(R (R Z7253 u74 74) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z336,Z5074,Z336,Z336⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5850,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),Z6799,(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),Z7555,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u77 Z652 77),Z5386,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1548 96),Z6066,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6962,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3566,(R Z7734 u98 98),Z3566,Z3566⟩⟩,⟨⟨Z967,Z5547,Z967,Z967⟩,⟨Z1797,(R Z6364 u98 98),Z1797,Z1797⟩,⟨(R u113 Z2604 113),Z7109,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4916,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u118 118),Z5768,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1995,Z6620,Z1995,Z1995⟩,⟨Z2985,(R Z7275 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z377,Z5215,Z377,Z377⟩,⟨Z1351,Z5871,Z1351,Z1351⟩,⟨(R (R Z2184 u74 74) u98 98),Z6822,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3236,(R Z7595 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z705 77),Z5415,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1600 96),Z6114,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z6994 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3688,(R Z7764 u98 98),Z3688,Z3688⟩⟩,⟨⟨Z992,Z5570,Z992,Z992⟩,⟨Z1820,Z6414,Z1820,Z1820⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7139,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4770,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5649,Z1030,Z1030⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨(R u54 Z2754 54),(R Z7206 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z285,Z4957,Z285,Z285⟩,⟨Z1191,Z5800,Z1191,Z1191⟩,⟨Z2027,Z6727,Z2027,Z2027⟩,⟨Z3031,Z7505,Z3031,Z3031⟩⟩,⟨⟨Z471,Z5308,Z471,Z471⟩,⟨(R u32 Z1426 32),(R Z5990 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2234 75),Z6889,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3394,(R Z7643 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5477,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6158,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),(R Z7041 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3862,Z7820,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z161,Z4817,Z161,Z161⟩,⟨Z1072,Z5707,Z1072,Z1072⟩,⟨Z1918,(R Z6538 u98 98),Z1918,Z1918⟩,⟨Z2829,(R (R Z7228 u74 74) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z308,Z5059,Z308,Z308⟩,⟨(R u32 Z1221 32),Z5827,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3086,Z7536,Z3086,Z3086⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5369,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z6036 u74 74),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u112 Z2287 112),(R Z6914 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3462,Z7664,Z3462,Z3462⟩⟩,⟨⟨Z929,Z5503,Z929,Z929⟩,⟨Z1723,(R Z6212 u74 74),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z7091,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4096⟩⟩,⟨⟨⟨Z185,Z4899,Z185,Z185⟩,⟨(R u54 Z1114 54),Z5748,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6580,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2888 u118 118),(R Z7258 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z347,Z5107,Z347,Z347⟩,⟨Z1307,Z5857,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u121 121),Z6804,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u61 (R u54 Z3163 54) 61),Z7569,(R u61 (R u54 Z3163 54) 61),(R u61 (R u54 Z3163 54) 61)⟩⟩,⟨⟨(R u77 Z659 77),Z5393,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1558 96),Z6073,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6967,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3617,(R Z7739 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z971,Z5554,Z971,Z971⟩,⟨Z1801,Z6373,Z1801,Z1801⟩,⟨(R u113 Z2614 113),Z7114,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4516⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4921,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1161,Z5776,Z1161,Z1161⟩,⟨Z2004,Z6641,Z2004,Z2004⟩,⟨Z2991,(R Z7281 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z382,Z5220,Z382,Z382⟩,⟨Z1378,Z5922,Z1378,Z1378⟩,⟨(R (R Z2188 u74 74) u98 98),Z6827,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3261 u125 125),Z7601,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z5423,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1604 96),Z6121,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R Z6999 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3758,Z7776,Z3758,Z3758⟩⟩,⟨⟨Z1004,Z5577,Z1004,Z1004⟩,⟨Z1826,Z6421,Z1826,Z1826⟩,⟨Z2669,Z7145,Z2669,Z2669⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4777,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5670,Z1038,Z1038⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6468,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7211 u74 74),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z289,Z4962,Z289,Z289⟩,⟨Z1195,Z5807,Z1195,Z1195⟩,⟨(R u48 Z2035 48),Z6736,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3045,Z7510,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z544 75),Z5332,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1440 96),Z5998,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6895,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3403,(R Z7648 u98 98),Z3403,Z3403⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5484,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1650 96),(R Z6182 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R Z7046 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3881⟩⟩,⟨⟨⟨Z172,Z4825,Z172,Z172⟩,⟨(R Z1090 u81 81),Z5723,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1923,(R Z6546 u98 98),Z1923,Z1923⟩,⟨Z2836,(R Z7232 u74 74),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5064,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1236 96),Z5833,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z6758 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3101,Z7542,Z3101,Z3101⟩⟩,⟨⟨(R Z590 u11 11),Z5373,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6052,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R Z2317 u13 13),(R Z6949 u98 98),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3510,Z7670,Z3510,Z3510⟩⟩,⟨⟨(R Z933 u81 81),Z5508,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6226 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2516 113),(R Z7097 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4200⟩⟩,⟨⟨⟨Z189,Z4905,Z189,Z189⟩,⟨Z1127,Z5757,Z1127,Z1127⟩,⟨(R (R Z1975 u98 98) u118 118),Z6596,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2958,(R Z7263 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z352,Z5179,Z352,Z352⟩,⟨(R Z1329 u25 25),Z5862,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2145,Z6810,Z2145,Z2145⟩,⟨(R Z3207 u125 125),Z7574,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5405,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1573 32),Z6085,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6973,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3652,(R Z7746 u98 98),Z3652,Z3652⟩⟩,⟨⟨(R Z983 u81 81),Z5558,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1811,Z6388,Z1811,Z1811⟩,⟨Z2626,(R Z7129 u98 98),Z2626,Z2626⟩,Z4588⟩⟩,⟨⟨⟨Z261,Z4926,Z261,Z261⟩,⟨Z1168,Z5780,Z1168,Z1168⟩,⟨Z2013,Z6661,Z2013,Z2013⟩,⟨(R Z2995 u121 121),Z7489,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z389,Z5230,Z389,Z389⟩,⟨(R u89 Z1390 89),Z5954,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2206,Z6849,Z2206,Z2206⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7606,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z749 u11 11),Z5428,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),(R Z6132 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z7005,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3762,Z7783,Z3762,Z3762⟩⟩,⟨⟨Z1015,Z5582,Z1015,Z1015⟩,⟨Z1843,Z6428,Z1843,Z1843⟩,⟨Z2676,Z7150,Z2676,Z2676⟩,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z5597,Z1021,Z1021⟩,⟨Z1863,(R Z6453 u98 98),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7159,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4933,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1181,Z5788,Z1181,Z1181⟩,⟨Z2019,Z6704,Z2019,Z2019⟩,⟨Z3006,Z7495,Z3006,Z3006⟩⟩,⟨⟨Z404,Z5261,Z404,Z404⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z5964 u74 74),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u75 Z2224 75),Z6863,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3331,Z7614,Z3331,Z3331⟩⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨(R u32 Z1633 32),Z6139,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),Z7019,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3829,Z7797,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4799,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1044,Z5694,Z1044,Z1044⟩,⟨Z1900,Z6480,Z1900,Z1900⟩,⟨Z2807,(R Z7218 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z294,Z5027,Z294,Z294⟩,⟨Z1200,Z5813,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z6742,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u121 121),(R Z7527 u98 98),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 Z555 75),Z5339,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1451 96),Z6014,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z6905 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3437,Z7654,Z3437,Z3437⟩⟩,⟨⟨Z922,Z5495,Z922,Z922⟩,⟨(R u96 Z1655 96),(R (R Z6193 u74 74) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z7082,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4012⟩⟩,⟨⟨⟨Z178,Z4868,Z178,Z178⟩,⟨(R u54 Z1099 54),Z5739,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1931,(R Z6564 u98 98),Z1931,Z1931⟩,⟨(R u54 Z2841 54),(R (R Z7249 u74 74) u98 98),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z333,Z5070,Z333,Z333⟩,⟨(R u96 Z1245 96),Z5845,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2087 9),Z6794,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u61 Z3115 61),Z7549,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R u77 Z646 77),Z5379,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1535 32),(R Z6062 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2339 77),Z6957,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3536,Z7682,Z3536,Z3536⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5529,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6356,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7104,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4912,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u118 118),Z5764,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1989,Z6614,Z1989,Z1989⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7270 u74 74),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z359,Z5192,Z359,Z359⟩,⟨(R u89 Z1340 89),Z5867,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2165,(R Z6819 u98 98),Z2165,Z2165⟩,⟨(R u61 Z3225 61),(R Z7591 u98 98),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨(R Z694 u13 13),Z5411,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1579 32),(R Z6102 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6979,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3683,(R Z7755 u98 98),Z3683,Z3683⟩⟩,⟨⟨Z989,Z5563,Z989,Z989⟩,⟨Z1817,Z6404,Z1817,Z1817⟩,⟨Z2648,(R Z7135 u98 98),Z2648,Z2648⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4760,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1027,Z5628,Z1027,Z1027⟩,⟨(R Z1868 u98 98),Z6458,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u54 Z2748 54),(R Z7202 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z277,Z4938,Z277,Z277⟩,⟨Z1187,Z5794,Z1187,Z1187⟩,⟨Z2024,(R Z6721 u98 98),Z2024,Z2024⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7502 u98 98),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u9 Z460 9),Z5287,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u75 Z1405 75),Z5981,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2230 75),(R Z6884 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3339,Z7621,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5471,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z6146,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z7031,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3859,Z7812,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z158,Z4811,Z158,Z158⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5703,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1911,(R Z6534 u98 98),Z1911,Z1911⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7223 u74 74),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z298,Z5056,Z298,Z298⟩,⟨(R u32 Z1215 32),Z5819,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6750 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,Z7532,Z3077,Z3077⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5362,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z6029,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z6910 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,Z7660,Z3454,Z3454⟩⟩,⟨⟨Z926,Z5500,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6205 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2485 112),Z7087,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4064⟩⟩,⟨⟨⟨Z182,Z4875,Z182,Z182⟩,⟨(R u54 Z1105 54),Z5743,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u54 Z1943 54),Z6574,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2872,(R (R Z7254 u74 74) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z343,Z5088,Z343,Z343⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5852,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6800,Z2110,Z2110⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),Z7562,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u77 Z653 77),Z5388,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1549 96),Z6068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6963,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3579,(R Z7735 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z968,Z5548,Z968,Z968⟩,⟨Z1798,Z6368,Z1798,Z1798⟩,⟨(R u113 Z2605 113),Z7110,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4392⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4917,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1148,Z5770,Z1148,Z1148⟩,⟨Z1996,Z6624,Z1996,Z1996⟩,⟨Z2986,(R Z7276 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z378,Z5216,Z378,Z378⟩,⟨(R Z1359 u74 74),Z5872,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),Z6823,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3255,Z7597,Z3255,Z3255⟩⟩,⟨⟨(R u77 Z706 77),Z5416,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1601 96),Z6116,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z6995 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩,⟨⟨Z993,Z5573,Z993,Z993⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨Z2664,Z7141,Z2664,Z2664⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4773,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1031,Z5652,Z1031,Z1031⟩,⟨Z1873,Z6464,Z1873,Z1873⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7207 u74 74),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z286,Z4958,Z286,Z286⟩,⟨Z1192,Z5801,Z1192,Z1192⟩,⟨Z2028,(R Z6731 u74 74),Z2028,Z2028⟩,⟨Z3032,Z7506,Z3032,Z3032⟩⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨(R u32 Z1430 32),(R Z5992 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2235 75),(R Z6891 u98 98),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3395,(R Z7644 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z6160,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R (R Z7043 u74 74) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3863,Z7821,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4819,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1076,Z5711,Z1076,Z1076⟩,⟨Z1919,(R Z6540 u98 98),Z1919,Z1919⟩,⟨Z2832,(R Z7229 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z309,Z5060,Z309,Z309⟩,⟨(R u96 Z1229 96),Z5828,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z6755 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3087,Z7537,Z3087,Z3087⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5370,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u77 Z1500 77),Z6045,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2295,(R Z6915 u74 74),Z2295,Z2295⟩,⟨Z3463,Z7665,Z3463,Z3463⟩⟩,⟨⟨(R Z930 u81 81),Z5504,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6220 u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4124⟩⟩,⟨⟨⟨Z186,Z4900,Z186,Z186⟩,⟨Z1116,Z5749,Z1116,Z1116⟩,⟨(R Z1972 u98 98),Z6586,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2890 u118 118),(R Z7259 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z348,Z5109,Z348,Z348⟩,⟨Z1322,Z5859,Z1322,Z1322⟩,⟨(R (R Z2135 u73 73) u121 121),Z6806,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u61 (R u54 Z3166 54) 61),Z7570,(R u61 (R u54 Z3166 54) 61),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨(R u77 Z660 77),Z5394,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1559 96),Z6074,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6968,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3618,(R Z7741 u98 98),Z3618,Z3618⟩⟩,⟨⟨Z972,Z5555,Z972,Z972⟩,⟨Z1808,Z6374,Z1808,Z1808⟩,⟨(R u113 Z2615 113),Z7115,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4528⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4922,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1164,Z5777,Z1164,Z1164⟩,⟨Z2006,Z6644,Z2006,Z2006⟩,⟨Z2992,(R Z7287 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z383,Z5225,Z383,Z383⟩,⟨(R (R Z1383 u11 11) u25 25),Z5930,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2189,(R Z6841 u98 98),Z2189,Z2189⟩,⟨Z3264,Z7602,Z3264,Z3264⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5424,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1605 96),Z6122,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z7001,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3759,Z7778,Z3759,Z3759⟩⟩,⟨⟨Z1005,Z5579,Z1005,Z1005⟩,⟨Z1828,Z6422,Z1828,Z1828⟩,⟨Z2670,Z7146,Z2670,Z2670⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4778,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z5671,Z1039,Z1039⟩,⟨(R (R (R Z1895 u5 5) u53 53) u165 165),Z6469,(R (R (R Z1895 u5 5) u53 53) u165 165),(R (R (R Z1895 u5 5) u53 53) u165 165)⟩,⟨Z2787,(R Z7212 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z290,Z4964,Z290,Z290⟩,⟨Z1196,Z5808,Z1196,Z1196⟩,⟨(R u48 Z2038 48),(R Z6738 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u121 121),(R Z7522 u98 98),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 Z545 75),Z5333,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1444 96),Z6000,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6897,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3405,(R Z7649 u98 98),Z3405,Z3405⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5486,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),(R Z6184 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7047 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3884⟩⟩,⟨⟨⟨Z173,Z4839,Z173,Z173⟩,⟨(R Z1091 u81 81),Z5724,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,(R Z6548 u98 98),Z1924,Z1924⟩,⟨Z2837,(R Z7234 u74 74),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5065,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1238 96),Z5834,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z6760 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3103,Z7543,Z3103,Z3103⟩⟩,⟨⟨Z591,Z5374,Z591,Z591⟩,⟨Z1519,Z6053,Z1519,Z1519⟩,⟨Z2326,Z6950,Z2326,Z2326⟩,⟨Z3512,Z7671,Z3512,Z3512⟩⟩,⟨⟨(R Z934 u81 81),Z5513,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,(R Z6228 u74 74),Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7098,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z4212⟩⟩,⟨⟨⟨Z190,Z4906,Z190,Z190⟩,⟨Z1133,Z5758,Z1133,Z1133⟩,⟨(R (R Z1976 u98 98) u118 118),Z6601,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2959,(R Z7265 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨Z1333,Z5863,Z1333,Z1333⟩,⟨Z2146,Z6811,Z2146,Z2146⟩,⟨(R (R Z3208 u118 118) u125 125),Z7575,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5407,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1574 32),Z6088,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6974,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3654,(R Z7748 u98 98),Z3654,Z3654⟩⟩,⟨⟨(R Z984 u81 81),Z5559,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z6392,Z1812,Z1812⟩,⟨Z2628,(R Z7130 u98 98),Z2628,Z2628⟩,Z4592⟩⟩,⟨⟨⟨Z262,Z4927,Z262,Z262⟩,⟨Z1172,Z5784,Z1172,Z1172⟩,⟨Z2014,Z6664,Z2014,Z2014⟩,⟨(R Z2996 u121 121),(R Z7491 u98 98),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z391,Z5234,Z391,Z391⟩,⟨(R u75 Z1394 75),Z5956,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2217,Z6852,Z2217,Z2217⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7608,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5429,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1624,Z6134,Z1624,Z1624⟩,⟨(R u112 Z2433 112),Z7007,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3763,Z7784,Z3763,Z3763⟩⟩,⟨⟨Z1016,Z5583,Z1016,Z1016⟩,⟨Z1844,Z6436,Z1844,Z1844⟩,⟨Z2677,Z7152,Z2677,Z2677⟩,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5608,Z1023,Z1023⟩,⟨(R Z1865 u98 98),(R Z6454 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2720 113),Z7160,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4934,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1184,Z5789,Z1184,Z1184⟩,⟨Z2021,(R Z6714 u74 74),Z2021,Z2021⟩,⟨Z3009,Z7497,Z3009,Z3009⟩⟩,⟨⟨Z405,Z5269,Z405,Z405⟩,⟨(R u89 Z1401 89),Z5977,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u75 Z2225 75),Z6865,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3333,Z7615,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5462,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1637 32),Z6140,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2460 48),Z7023,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3830,Z7799,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4804,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5697,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1901,Z6484,Z1901,Z1901⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7219 u74 74),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z295,Z5028,Z295,Z295⟩,⟨(R u32 Z1203 32),Z5814,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),Z6744,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R Z7528 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z556 75),Z5353,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1452 96),Z6016,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R (R Z6907 u74 74) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3439,Z7656,Z3439,Z3439⟩⟩,⟨⟨Z923,Z5496,Z923,Z923⟩,⟨(R u96 Z1656 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z7083,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4020⟩⟩,⟨⟨⟨Z179,Z4870,Z179,Z179⟩,⟨Z1101,Z5740,Z1101,Z1101⟩,⟨(R u54 Z1934 54),Z6569,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2843 54),(R (R Z7250 u74 74) u98 98),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z334,Z5071,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5848,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2090 9),(R Z6796 u98 98),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u61 Z3121 61),Z7550,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R u77 Z647 77),Z5380,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1546 96),(R Z6064 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u125 125),Z6959,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3542,Z7685,Z3542,Z3542⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5534,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6361 u98 98),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2602 113),Z7105,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4288⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4913,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1145 u118 118),Z5765,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1990,Z6616,Z1990,Z1990⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7272 u74 74),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z374,Z5212,Z374,Z374⟩,⟨(R u89 Z1342 89),Z5869,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2168,Z6820,Z2168,Z2168⟩,⟨(R u61 Z3226 61),(R Z7593 u98 98),(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨(R Z695 u13 13),Z5413,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1582 32),(R Z6104 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6980,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3684,(R Z7757 u98 98),Z3684,Z3684⟩⟩,⟨⟨Z990,Z5564,Z990,Z990⟩,⟨Z1818,(R Z6410 u98 98),Z1818,Z1818⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7137,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,Z5643,Z1028,Z1028⟩,⟨Z1869,Z6460,Z1869,Z1869⟩,⟨(R u54 Z2749 54),(R Z7203 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z283,Z4952,Z283,Z283⟩,⟨Z1188,Z5795,Z1188,Z1188⟩,⟨Z2025,Z6724,Z2025,Z2025⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7503,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u9 Z466 9),Z5303,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u75 Z1406 75),Z5982,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2231 75),Z6887,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3341,Z7627,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5473,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2469 48),(R Z7039 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3860,Z7813,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,Z4815,Z159,Z159⟩,⟨Z1070,Z5704,Z1070,Z1070⟩,⟨Z1912,(R Z6536 u98 98),Z1912,Z1912⟩,⟨Z2815,(R Z7224 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z299,Z5057,Z299,Z299⟩,⟨(R u32 Z1218 32),Z5824,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6751 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,Z7533,Z3078,Z3078⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5363,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1466,Z6030,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z6911 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3458,Z7661,Z3458,Z3458⟩⟩,⟨⟨Z927,Z5501,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6206 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2487 112),Z7088,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4068⟩⟩,⟨⟨⟨Z183,Z4877,Z183,Z183⟩,⟨(R u54 Z1108 54),Z5744,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,⟨Z2873,(R (R Z7255 u74 74) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z345,Z5100,Z345,Z345⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5855,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6802,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z7564,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u77 Z654 77),Z5389,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1556 96),Z6070,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z6964,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3615,(R Z7737 u98 98),Z3615,Z3615⟩⟩,⟨⟨Z969,Z5550,Z969,Z969⟩,⟨Z1799,Z6370,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z7111,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4919,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1159,Z5772,Z1159,Z1159⟩,⟨Z2001,Z6632,Z2001,Z2001⟩,⟨Z2987,(R Z7279 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z379,Z5217,Z379,Z379⟩,⟨Z1360,Z5874,Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u98 98),Z6825,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3258 u125 125),Z7598,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u77 Z707 77),Z5417,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1602 96),Z6118,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6997 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3715,Z7772,Z3715,Z3715⟩⟩,⟨⟨Z999,Z5574,Z999,Z999⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨Z2666,Z7142,Z2666,Z2666⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z5668,Z1036,Z1036⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6465,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7208 u74 74),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z287,Z4960,Z287,Z287⟩,⟨Z1193,Z5803,Z1193,Z1193⟩,⟨Z2029,Z6734,Z2029,Z2029⟩,⟨Z3035,Z7508,Z3035,Z3035⟩⟩,⟨⟨Z475,Z5318,Z475,Z475⟩,⟨(R u32 Z1431 32),Z5994,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6892,Z2236,Z2236⟩,⟨Z3397,(R Z7645 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z883,Z5479,Z883,Z883⟩,⟨(R u96 Z1648 96),Z6162,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z7044 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3864,Z7827,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4820,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1077,Z5713,Z1077,Z1077⟩,⟨Z1920,(R Z6541 u98 98),Z1920,Z1920⟩,⟨Z2834,(R Z7230 u74 74),Z2834,Z2834⟩⟩,⟨⟨Z310,Z5062,Z310,Z310⟩,⟨(R u96 Z1232 96),Z5831,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z6756 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3092,Z7539,Z3092,Z3092⟩⟩,⟨⟨Z565,Z5371,Z565,Z565⟩,⟨(R u89 Z1503 89),Z6048,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u61 Z2303 61),Z6946,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3464,Z7667,Z3464,Z3464⟩⟩,⟨⟨(R Z931 u81 81),Z5505,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6221 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2511 113),Z7093,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4164⟩⟩,⟨⟨⟨Z187,Z4903,Z187,Z187⟩,⟨Z1122,Z5750,Z1122,Z1122⟩,⟨(R (R Z1973 u98 98) u118 118),Z6588,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R Z7261 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z349,Z5137,Z349,Z349⟩,⟨Z1325,Z5860,Z1325,Z1325⟩,⟨Z2136,(R Z6808 u98 98),Z2136,Z2136⟩,⟨(R u61 (R u54 Z3167 54) 61),Z7571,(R u61 (R u54 Z3167 54) 61),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨(R u77 Z664 77),Z5401,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1560 96),Z6076,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6969,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3619,(R Z7744 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z979,Z5556,Z979,Z979⟩,⟨Z1809,Z6376,Z1809,Z1809⟩,⟨(R u113 Z2616 113),Z7116,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4923,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,Z5778,Z1165,Z1165⟩,⟨Z2007,Z6648,Z2007,Z2007⟩,⟨(R Z2993 u121 121),(R Z7288 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z385,Z5226,Z385,Z385⟩,⟨(R u89 Z1388 89),Z5938,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2197,(R Z6842 u98 98),Z2197,Z2197⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7603,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5425,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1606 96),Z6124,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z7002,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3760,Z7779,Z3760,Z3760⟩⟩,⟨⟨Z1010,Z5580,Z1010,Z1010⟩,⟨Z1834,Z6423,Z1834,Z1834⟩,⟨Z2673,Z7148,Z2673,Z2673⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4779,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1040,Z5679,Z1040,Z1040⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6472,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2795,(R Z7213 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z291,Z4971,Z291,Z291⟩,⟨Z1197,Z5809,Z1197,Z1197⟩,⟨(R u48 Z2039 48),Z6739,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u121 121),(R Z7523 u98 98),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z546 75),Z5334,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1445 96),Z6002,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6898,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3433,(R Z7650 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5487,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),(R Z6185 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R Z7049 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3885⟩⟩,⟨⟨⟨Z174,Z4848,Z174,Z174⟩,⟨(R Z1093 u81 81),Z5728,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1925,(R Z6556 u98 98),Z1925,Z1925⟩,⟨Z2838,(R Z7235 u74 74),Z2838,Z2838⟩⟩,⟨⟨Z329,Z5066,Z329,Z329⟩,⟨(R u96 Z1241 96),Z5835,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z6761 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3104,Z7544,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z600 75),Z5376,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1523 32),Z6054,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2328 77),Z6951,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3514,Z7674,Z3514,Z3514⟩⟩,⟨⟨Z936,Z5522,Z936,Z936⟩,⟨Z1770,Z6349,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z7099,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4216⟩⟩,⟨⟨⟨Z191,Z4907,Z191,Z191⟩,⟨Z1138,Z5759,Z1138,Z1138⟩,⟨Z1977,Z6602,Z1977,Z1977⟩,⟨Z2962,(R Z7266 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z354,Z5187,Z354,Z354⟩,⟨(R u89 Z1335 89),Z5864,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2153,Z6812,Z2153,Z2153⟩,⟨Z3211,(R Z7588 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5408,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1575 32),Z6089,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6975,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3656,(R Z7750 u98 98),Z3656,Z3656⟩⟩,⟨⟨(R Z985 u81 81),Z5560,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1813,Z6396,Z1813,Z1813⟩,⟨Z2645,(R Z7131 u98 98),Z2645,Z2645⟩,Z4596⟩⟩,⟨⟨⟨Z263,Z4928,Z263,Z263⟩,⟨Z1175,Z5785,Z1175,Z1175⟩,⟨Z2015,Z6668,Z2015,Z2015⟩,⟨(R Z2997 u121 121),Z7492,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z395,Z5248,Z395,Z395⟩,⟨(R u89 Z1397 89),Z5958,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2218,Z6854,Z2218,Z2218⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7609,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5430,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u32 Z1628 32),Z6136,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2435 112),Z7009,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3764,Z7785,Z3764,Z3764⟩⟩,⟨⟨Z1017,Z5584,Z1017,Z1017⟩,⟨Z1851,Z6440,Z1851,Z1851⟩,⟨Z2678,Z7154,Z2678,Z2678⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,Z5621,Z1024,Z1024⟩,⟨(R Z1866 u98 98),(R Z6456 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2726 113),Z7167,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z275,Z4935,Z275,Z275⟩,⟨Z1185,Z5792,Z1185,Z1185⟩,⟨Z2022,Z6718,Z2022,Z2022⟩,⟨Z3018,Z7498,Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5277,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5978,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u75 Z2228 75),Z6866,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3335,Z7616,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5464,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1639 32),Z6142,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),Z7024,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3831,Z7800,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4805,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5698,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1905,Z6486,Z1905,Z1905⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7220 u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z296,Z5030,Z296,Z296⟩,⟨(R u32 Z1209 32),Z5815,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6745,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,(R Z7529 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z557 75),Z5359,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1456 96),Z6020,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z6908 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,Z7657,Z3451,Z3451⟩⟩,⟨⟨Z924,Z5497,Z924,Z924⟩,⟨(R u96 Z1657 96),(R Z6202 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z7085 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4052⟩⟩,⟨⟨⟨Z180,Z4872,Z180,Z180⟩,⟨(R u54 Z1102 54),Z5741,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u54 Z1936 54),Z6570,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2844 54),(R (R Z7251 u74 74) u98 98),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z335,Z5072,Z335,Z335⟩,⟨(R u89 Z1281 89),Z5849,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u9 Z2096 9),Z6798,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),Z7553,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u77 Z648 77),Z5381,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1547 96),Z6065,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z6961 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3564,(R Z7733 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5543,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1796,(R Z6362 u98 98),Z1796,Z1796⟩,⟨(R u113 Z2603 113),(R Z7108 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4915,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u118 118),Z5767,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1993,Z6618,Z1993,Z1993⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7274 u74 74),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z375,Z5213,Z375,Z375⟩,⟨Z1348,Z5870,Z1348,Z1348⟩,⟨(R Z2183 u98 98),Z6821,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3229,(R Z7594 u98 98),Z3229,Z3229⟩⟩,⟨⟨Z697,Z5414,Z697,Z697⟩,⟨(R u96 Z1599 96),Z6113,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6992 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3686,(R Z7763 u98 98),Z3686,Z3686⟩⟩,⟨⟨Z991,Z5565,Z991,Z991⟩,⟨Z1819,(R Z6412 u98 98),Z1819,Z1819⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7138,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5645,Z1029,Z1029⟩,⟨(R Z1870 u98 98),Z6461,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u54 Z2750 54),(R (R Z7205 u74 74) u98 98),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z284,Z4956,Z284,Z284⟩,⟨Z1190,Z5798,Z1190,Z1190⟩,⟨Z2026,Z6725,Z2026,Z2026⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7504,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u9 Z469 9),Z5307,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1420 32),Z5984,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2233 75),Z6888,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3393,Z7630,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5476,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6156,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R Z7040 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3861,Z7819,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,Z4816,Z160,Z160⟩,⟨Z1071,Z5706,Z1071,Z1071⟩,⟨Z1917,(R Z6537 u98 98),Z1917,Z1917⟩,⟨Z2827,(R Z7225 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z300,Z5058,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5825,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6752 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3080,Z7535,Z3080,Z3080⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5368,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z6032,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2286 112),(R Z6913 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3460,Z7663,Z3460,Z3460⟩⟩,⟨⟨Z928,Z5502,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6208 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4080⟩⟩,⟨⟨⟨Z184,Z4878,Z184,Z184⟩,⟨(R u54 Z1113 54),Z5747,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1959,Z6578,Z1959,Z1959⟩,⟨(R Z2887 u118 118),(R Z7257 u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z346,Z5106,Z346,Z346⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5856,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6803,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3158,(R Z7568 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z658 77),Z5391,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1557 96),Z6072,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6965,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3616,(R Z7738 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z970,Z5551,Z970,Z970⟩,⟨Z1800,Z6372,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7112,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4920,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z5775,Z1160,Z1160⟩,⟨Z2002,Z6640,Z2002,Z2002⟩,⟨Z2988,(R Z7280 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z380,Z5218,Z380,Z380⟩,⟨Z1369,(R Z5914 u98 98),Z1369,Z1369⟩,⟨(R (R Z2187 u74 74) u98 98),Z6826,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3260 u125 125),Z7599,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z723 u74 74),Z5422,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),Z6120,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6998 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3733,Z7773,Z3733,Z3733⟩⟩,⟨⟨Z1002,Z5576,Z1002,Z1002⟩,⟨Z1824,Z6420,Z1824,Z1824⟩,⟨Z2668,Z7143,Z2668,Z2668⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4775,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1037,Z5669,Z1037,Z1037⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6466,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7209 u74 74),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z288,Z4961,Z288,Z288⟩,⟨Z1194,Z5805,Z1194,Z1194⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,⟨Z3044,Z7509,Z3044,Z3044⟩⟩,⟨⟨Z478,Z5330,Z478,Z478⟩,⟨(R u32 Z1432 32),Z5996,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6893,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3399,(R Z7646 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨(R u96 Z1649 96),Z6164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z7045 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3875,Z7828,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4821,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1089 u81 81),Z5720,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1922,(R Z6544 u98 98),Z1922,Z1922⟩,⟨Z2835,(R Z7231 u74 74),Z2835,Z2835⟩⟩,⟨⟨Z320,Z5063,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5832,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z6757 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3100,Z7540,Z3100,Z3100⟩⟩,⟨⟨(R Z588 u11 11),Z5372,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6050,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u61 Z2312 61),Z6947,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3467,Z7669,Z3467,Z3467⟩⟩,⟨⟨(R Z932 u81 81),Z5506,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6224 u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2513 113),Z7095,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4196⟩⟩,⟨⟨⟨Z188,Z4904,Z188,Z188⟩,⟨Z1124,Z5751,Z1124,Z1124⟩,⟨(R Z1974 u118 118),Z6592,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2946,(R Z7262 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z351,Z5164,Z351,Z351⟩,⟨Z1327,Z5861,Z1327,Z1327⟩,⟨Z2144,Z6809,Z2144,Z2144⟩,⟨(R (R Z3206 u118 118) u125 125),Z7572,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5404,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1561 96),Z6080,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6972 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3620,(R Z7745 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z980,Z5557,Z980,Z980⟩,⟨Z1810,Z6380,Z1810,Z1810⟩,⟨(R u113 Z2617 113),(R Z7128 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4576⟩⟩,⟨⟨⟨Z247,Z4924,Z247,Z247⟩,⟨Z1167,Z5779,Z1167,Z1167⟩,⟨Z2010,Z6660,Z2010,Z2010⟩,⟨(R Z2994 u121 121),(R Z7290 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z386,Z5228,Z386,Z386⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5942,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2203,(R Z6844 u98 98),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7605,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z748 u13 13),Z5427,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1607 96),(R Z6130 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7003,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3761,Z7780,Z3761,Z3761⟩⟩,⟨⟨Z1014,Z5581,Z1014,Z1014⟩,⟨Z1839,Z6424,Z1839,Z1839⟩,⟨Z2675,Z7149,Z2675,Z2675⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4780,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z5681,Z1041,Z1041⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6477,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2796,(R Z7215 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z292,Z5001,Z292,Z292⟩,⟨Z1198,Z5811,Z1198,Z1198⟩,⟨(R u48 Z2041 48),Z6740,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3048 u121 121),(R Z7524 u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u75 Z547 75),Z5336,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1446 96),Z6006,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z6899,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3434,Z7652,Z3434,Z3434⟩⟩,⟨⟨Z920,Z5492,Z920,Z920⟩,⟨(R u96 Z1653 96),(R Z6186 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R Z7050 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3976⟩⟩,⟨⟨⟨Z175,Z4860,Z175,Z175⟩,⟨(R Z1094 u81 81),Z5734,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1929,(R Z6557 u98 98),Z1929,Z1929⟩,⟨Z2839,(R Z7236 u74 74),Z2839,Z2839⟩⟩,⟨⟨Z330,Z5067,Z330,Z330⟩,⟨(R u96 Z1242 96),Z5836,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z6762 u74 74),Z2083,Z2083⟩,⟨(R u61 Z3108 61),Z7546,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z611,Z5377,Z611,Z611⟩,⟨(R u32 Z1532 32),Z6056,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z6952,Z2332,Z2332⟩,⟨Z3515,Z7675,Z3515,Z3515⟩⟩,⟨⟨Z941,Z5524,Z941,Z941⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6352,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2552 113),Z7100,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4220⟩⟩,⟨⟨⟨Z192,Z4910,Z192,Z192⟩,⟨Z1142,Z5760,Z1142,Z1142⟩,⟨Z1980,Z6604,Z1980,Z1980⟩,⟨Z2965,(R Z7268 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z356,Z5188,Z356,Z356⟩,⟨(R u89 Z1337 89),Z5865,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2156,Z6815,Z2156,Z2156⟩,⟨(R u61 Z3222 61),(R Z7589 u98 98),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5409,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1576 32),Z6092,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),Z6976,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3658,(R Z7751 u98 98),Z3658,Z3658⟩⟩,⟨⟨(R Z986 u81 81),Z5561,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z6401,Z1814,Z1814⟩,⟨Z2646,(R Z7133 u98 98),Z2646,Z2646⟩,Z4620⟩⟩,⟨⟨⟨Z267,Z4930,Z267,Z267⟩,⟨Z1177,Z5786,Z1177,Z1177⟩,⟨Z2016,Z6692,Z2016,Z2016⟩,⟨Z2999,Z7493,Z2999,Z2999⟩⟩,⟨⟨Z401,Z5258,Z401,Z401⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5960,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u75 Z2219 75),Z6856,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7610,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z765 77),Z5441,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1629 32),Z6137,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),Z7016,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3826,Z7791,Z3826,Z3826⟩⟩,⟨⟨Z1018,Z5585,Z1018,Z1018⟩,⟨Z1852,Z6442,Z1852,Z1852⟩,⟨Z2679,Z7155,Z2679,Z2679⟩,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34309 ok34309)
