import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s32261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 108862657576996) (lf 57349)) (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 9150539925943575281722) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 693635708220506124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 95668115988614) (lf 3244369) (lf 122059079008326) (lf 95668115988614)) (node (lf 11879686309) (lf 8412616103305648078876) (lf 11879686309) (lf 11879686309)) (node (lf 134705007206549) (lf 9371954913417183887446) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084153425) (lf 1071953475719790604) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7969822190145161576596) (lf 92369177608216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 7379472340983537303592) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 936847138716516372) (lf 8389402717) (lf 8389402717)) (node (lf 16980549861) (lf 8707556838504631844884) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 123156980039726) (lf 1318945) (lf 1318945)) (node (lf 12953493677) (lf 9150395803058917769260) (lf 12953493677) (lf 12953493677)) (node (lf 9445746397716005191840) (lf 1071986465699643500) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304358985951) (lf 118757591285786) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 7674638261661448142890) (lf 1409359877)) (node (lf 128104447402121) (lf 9150666008041444212760) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9371954901322555981888) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 10334978060) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283283) (lf 3211615) (lf 130856380121176) (lf 117110136283283)) (node (lf 97318524510351) (lf 9150593952646429409308) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061472918) (lf 9372081023002843512934) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057856721) (lf 1044949469739221004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102265185853586) (lf 125354795368476) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564839) (lf 9150422822457658785832) (lf 1564839) (lf 1564839)) (node (lf 1576329145255452758) (lf 1153057305031344160) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 113643749955258445950943320) (lf 96766955749396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8265006124671624773784) (lf 126456722931776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 8486457131592242069548) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 78074452492296) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 8707863086577828479002) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8191291210914331230250) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 9150341751067296202780) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712271) (lf 9298167929425630068808) (lf 1712271) (lf 1712271)) (node (lf 138554573168812) (lf 990879885126008844) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10268893319) (lf 3211631) (lf 140753461313646) (lf 10268893319)) (node (lf 35737416622125) (lf 7379454321087469649950) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972287513) (lf 135800021008396) (lf 48933972287513) (lf 48933972287513)) (node (lf 958547) (lf 1153043558988234764) (lf 958547) (lf 958547))) (node (node (lf 121506572230805) (lf 139648580960286) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329689) (lf 1112511165563125808) (lf 70925010329689) (lf 70925010329689)) (node (lf 8523849851) (lf 8117459186528457113620) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 9298194935630231552044) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 8707601867903835865096) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 118757993938976) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001325701) (lf 3440955) (lf 140749300564016) (lf 92919001325701)) (node (lf 59926672416811) (lf 8855220867485170778140) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 792726996127137804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119307280507029) (lf 3473785) (lf 9445732879214366670928) (lf 119307280507029)) (node (lf 132503030849705) (lf 8855220868584682405918) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622493385) (lf 135805256138764) (lf 123709622493385) (lf 123709622493385)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 102266124582956) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845889723) (lf 9298275998224501112872) (lf 16845889723) (lf 16845889723)) (node (lf 123710025212113) (lf 17181892736) (lf 123710025212113) (lf 123710025212113)) (node (lf 16980599021) (lf 8117288053041151606810) (lf 16980599021) (lf 16980599021))) (node (node (lf 8412526040113556504708) (lf 138553498501216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 8855401021365870575662) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273269289) (lf 130851011411976) (lf 57731273269289) (lf 57731273269289)) (node (lf 3318163) (lf 8707854082677108604960) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 122056797306916) (lf 286727)) (node (lf 57727112224777) (lf 7896107267041817853976) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 8855473085556978401338) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404841) (lf 792714901499052044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 3375445) (lf 140750776959046) (lf 10403094675)) (node (lf 1062946280693907620) (lf 9298059818845317169180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 9298185957018279116896) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111225898279995991999184944) (lf 14764703756) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 9150359772062875484200) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218709) (lf 1112477079225761818) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 7674566191972782178324) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625612834976808796184) (lf 138550143057966) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16980123805) (lf 9150422824656682041388) (lf 16980123805) (lf 16980123805)) (node (lf 6913040483) (lf 666607512983797768) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 129752707727386) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 8781442906086034505770) (lf 2483200005)) (node (lf 101716168319113) (lf 9297870667660967264284) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258696) (lf 7896161336625625464904) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579047833768) (lf 990876586591076364) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117110136283269) (lf 3318163) (lf 129757136912476) (lf 117110136283269)) (node (lf 131404458762415) (lf 9150611967044938924060) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526426882133) (lf 9372081032898448162936) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507057660081) (lf 999917870841004044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129505521691) (lf 138548935098396) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 8265042157312772997160) (lf 2023591) (lf 2023591)) (node (lf 15101321431) (lf 1112510065246175268) (lf 15101321431) (lf 15101321431)) (node (lf 113643749955258445145505848) (lf 8191147083631627206676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 9371900847131911159852) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 6051225685288554807304) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889525345) (lf 8117306070738196004896) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 8707854088174666743850) (lf 11208351879)) (node (lf 1342097980676988962) (lf 6862963500321660567580) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1958111) (lf 9150611991234194735176) (lf 1958111) (lf 1958111)) (node (lf 69826572574823) (lf 1071944679626637324) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 3309935) (lf 8707800060372300988486) (lf 10671546503)) (node (lf 62126769446959) (lf 6420241643651337650206) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769369) (lf 98417699536908) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023669) (lf 8559955861018387841038) (lf 2023669) (lf 2023669))) (node (node (lf 14832378013) (lf 109962437656616) (lf 14832378013) (lf 14832378013)) (node (lf 16711688377) (lf 9150548923247225389096) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 13960110160) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980598971) (lf 8781587009179482718228) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905424130211) (lf 139652204838996) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575601) (lf 9372062976718496792620) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266164902) (lf 96766150443016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250817) (lf 129753110380576) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 900803497552822404) (lf 3375425) (lf 8191291214212866113584) (lf 900803497552822404)) (node (lf 26941055082509) (lf 7379535384781250838556) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661972979858) (lf 8855473099850629562452) (lf 117661972979858) (lf 117661972979858)) (node (lf 62129856946281) (lf 972870983906312204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954912905) (lf 3375485) (lf 9445804936808404729936) (lf 88520954912905)) (node (lf 864788446912544936) (lf 8855392005370522796062) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136903762026649) (lf 806234502782550030) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389599349) (lf 127552879132686) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 117659287601196) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911211163) (lf 7379481350381815316524) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490649) (lf 1112511167710609488) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050861) (lf 7674584209669826576410) (lf 17249050861) (lf 17249050861))) (node (node (lf 6912548903) (lf 136354743648356) (lf 6912548903) (lf 6912548903)) (node (lf 1468220762355195910) (lf 9150611976940543574062) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500738633) (lf 8560181037701221892104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227913) (lf 6494019616045590200356) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 7969885242734605287460) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 9150485864056349065240) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 119311039013063) (lf 9298239979323086733370) (lf 119311039013063) (lf 119311039013063)) (node (lf 132506789388489) (lf 990873288056143884) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161240211) (lf 3408215) (lf 127557308317776) (lf 14161240211)) (node (lf 61026184060943) (lf 9150539909450900865052) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232775721031) (lf 9372063005305799114848) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192107217) (lf 15972810764) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1270046982769180699) (lf 95667980976156) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 93696104730989123072213014) (lf 8264925063722461151272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553499295900) (lf 1112511164086730778) (lf 138553499295900) (lf 138553499295900)) (node (lf 974951) (lf 8707583860102396117012) (lf 974951) (lf 974951))) (node (node (lf 88521357631641) (lf 109963645616186) (lf 88521357631641) (lf 88521357631641)) (node (lf 1135012671697354924) (lf 7896107278036934131756) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 126459139874978) (lf 792708304429219848) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023841393) (lf 8560226083593100328986) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3162411) (lf 120957688315946) (lf 1105927)) (node (lf 128105521225897) (lf 6862945485923151052828) (lf 128105521225897) (lf 128105521225897)) (node (lf 893009) (lf 9298113886230101524552) (lf 893009) (lf 893009)) (node (lf 62129722662957) (lf 1153006175592333324) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 129757271130206) (lf 7822230218758660702340)) (node (lf 131404458746027) (lf 9298194926834138529820) (lf 131404458746027) (lf 131404458746027)) (node (lf 53332287348761) (lf 16577003528) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419117745) (lf 1153040260453302284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888187405) (lf 109961766567966) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543157) (lf 9150485872852442087464) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 1062947929759514666) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956185305) (lf 118757188632596) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15235063971) (lf 125357748158536) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 9298122878036193493036) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611172) (lf 87970057289736) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926084087873) (lf 8117333092335960277024) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740061028098481635332) (lf 3522869) (lf 108863462883376) (lf 9740061028098481635332)) (node (lf 837765199746654370) (lf 8412490002516081475612) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 9298239987019668127816) (lf 1712209) (lf 1712209)) (node (lf 1648386740367253606) (lf 11006148620) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1253401) (lf 3482023) (lf 8191327260602071187536) (lf 1253401)) (node (lf 11216124826914795126824) (lf 7822194193255813709854) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103972048106303450790821912) (lf 2023436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007219) (lf 90169483231246) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 125355600674856) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 8486529186987256873000) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 16577658968) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889492573) (lf 9445723839029763080212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229469349) (lf 131955757547606) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744801) (lf 7822320302841473335342) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 8707655911099364409352) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 7969930276531855818784) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 900812294652502148) (lf 3162439) (lf 8560280138883256778800) (lf 900812294652502148)) (node (lf 11068532859376786292748) (lf 8855274910680699322396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544200349672429731860) (lf 9298239993616737894484) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856913489) (lf 1153014971685486604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280490633) (lf 3473789) (lf 9445723876413158424664) (lf 119307280490633)) (node (lf 1080969475564880040) (lf 9371954882630858309662) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9150593986187843240136) (lf 1071955127135223822) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8389566565) (lf 8560280120191559106574) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 131952938975276) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953542829) (lf 8486285994806401679404) (lf 12953542829) (lf 12953542829)) (node (lf 123709890961569) (lf 1112511168515915868) (lf 123709890961569) (lf 123709890961569)) (node (lf 16980549853) (lf 7674611231267590848538) (lf 16980549853) (lf 16980549853))) (node (node (lf 11342766215) (lf 136354877866086) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 9298239972726016966702) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 9445669789237164769288) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 8117333094534983532580) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335443) (lf 3408159) (lf 8117540260117842952228) (lf 1335443)) (node (lf 92919941079177) (lf 9150539907251877609496) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 9372080998813587701818) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 720660604922314764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 120960775323736) (lf 83418980840616371454885892)) (node (lf 91276186993368266130636814) (lf 9298122869240100470812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074417) (lf 990900775847247884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 837756402579759250) (lf 109961632350236) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 9371729708147047514152) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 12013797408) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023655) (lf 7674584206371291693076) (lf 2023655) (lf 2023655))) (node (node (lf 123705863938201) (lf 126456320278586) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 9298059827641410191404) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 990866690986311688) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808609) (lf 8191345245313766752282) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 130853293113386) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 7895963154052764991516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 892941) (lf 8855401035659521736776) (lf 892941) (lf 892941)) (node (lf 132507057823917) (lf 10737680396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3457383) (lf 130857453863016) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 9298275991627431346204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287332425) (lf 98415820259340) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107209818288) (lf 1153042459476590604) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88521223397525) (lf 126454441230366) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 12013928496) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445854497302812229816) (lf 129752305074196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8338730055520019054755) (lf 138551887888456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 9298167914032467279916) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 90169080578056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 8191147090228696973344) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205152083657170950) (lf 3473719) (lf 122057602613296) (lf 9740205152083657170950)) (node (lf 102266259726498) (lf 9297933718055750565916) (lf 102266259726498) (lf 102266259726498)) (node (lf 16174948553) (lf 8265105231896812109908) (lf 16174948553) (lf 16174948553)) (node (lf 1648386740300070958) (lf 990882084149297164) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 48930482233353) (lf 3375481) (lf 8560280156475442823248) (lf 48930482233353)) (node (lf 97318524526761) (lf 8486276979910565527582) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509769) (lf 135804182265868) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 7674638246268285353998) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 138549740404776) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104749883086422042) (lf 9150620980841263448104) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 70925010280481) (lf 16577790056) (lf 70925010280481) (lf 70925010280481)) (node (lf 14020088513050675347548) (lf 6493974574551758274586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 125359358771296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559265) (lf 9150485876150976970798) (lf 17248559265) (lf 17248559265)) (node (lf 62129454243913) (lf 120955406614536) (lf 62129454243913) (lf 62129454243913)) (node (lf 9482761497348356702400) (lf 9445669802431304302624) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 148436083138566) (lf 3293511) (lf 8781695110963702595632) (lf 148436083138566)) (node (lf 130304007577771) (lf 8855301932278463594524) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530389) (lf 9372081013107238862932) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 990888681219162124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428072601) (lf 3408255) (lf 9445777921807710224476) (lf 119309428072601)) (node (lf 1482931) (lf 9298239963929923944478) (lf 1482931) (lf 1482931)) (node (lf 9150593986187708924056) (lf 806237801720135700) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980582645) (lf 84672327663636) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 102266258800686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12550840477) (lf 9371729710346070769708) (lf 12550840477) (lf 12550840477)) (node (lf 141302345441489) (lf 1112516666208354398) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023726687) (lf 8117360110635189665818) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11745419399) (lf 138554572243056) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789254) (lf 7822320309438543102010) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807456308923179341512744) (lf 9529573388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162383) (lf 7674638258362913259556) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 114360215797796) (lf 155653)) (node (lf 31339370061861) (lf 6346391613663047041048) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745223) (lf 9298113878533520130106) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 720657306387382284) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3260753) (lf 127556637229126) (lf 1204243)) (node (lf 130304007577765) (lf 8486403079600620503068) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269854716114) (lf 8855473100950141190230) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084153393) (lf 13288128524) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7969822186296669536392) (lf 94568200896536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363716797751741530148) (lf 7822194198753371848744) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 1112503467102568468) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 6272613642368306118676) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 126455514972206) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953493661) (lf 7822257251347178405932) (lf 12953493661) (lf 12953493661)) (node (lf 9445746397715736690848) (lf 1112519965682810988) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099734106334) (lf 120956614574106) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 8117360119431282688042) (lf 2483101701)) (node (lf 101716705222821) (lf 7895918118056491204636) (lf 101716705222821) (lf 101716705222821)) (node (lf 1044953874766045382) (lf 9150666030031676768320) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150666052579048063144) (lf 891797393312530444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 99516071190661) (lf 3244383) (lf 140751984918616) (lf 99516071190661)) (node (lf 97318524477583) (lf 9298167905236374257692) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 1071971067906097164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 9297996775047603634216) (lf 1564823) (lf 1564823)) (node (lf 1576312652513853470) (lf 806237802793877540) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 113643749955258445950943288) (lf 7305703368091958116372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1008911880453079196) (lf 131954281152576) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 8855392013067104190508) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 81372987424776) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590897) (lf 8781650062872800903194) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 8560226092389193351210) (lf 11208302727)) (node (lf 1400875) (lf 9297915703657241051164) (lf 1400875) (lf 1400875)) (node (lf 1827015) (lf 9371954905720602493000) (lf 1827015) (lf 1827015)) (node (lf 138554371768492) (lf 999887084514967564) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14429659287) (lf 3244399) (lf 7969930297422576746566) (lf 14429659287)) (node (lf 62125695688749) (lf 8855193846986918133790) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426865689) (lf 98417028366348) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007699) (lf 1153049056546455564) (lf 1007699) (lf 1007699))) (node (node (lf 14832345243) (lf 94569274638376) (lf 14832345243) (lf 14832345243)) (node (lf 16711622837) (lf 9371900844932887904296) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 13289021510) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389615675) (lf 8560181044298291658772) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274378863047984037892) (lf 131955623329876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 9298239971626505338924) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266394310) (lf 93467615510536) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751857) (lf 120957017227296) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 110511187370117) (lf 3473723) (lf 8191246178216592326704) (lf 110511187370117)) (node (lf 24741897609229) (lf 9150368772665060474908) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 11408850956) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520954929289) (lf 3539321) (lf 8707908152260916215888) (lf 88520954929289)) (node (lf 132504104607919) (lf 9297942726354516951070) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622493337) (lf 129754385448972) (lf 123709622493337) (lf 123709622493337)) (node (lf 1859763) (lf 118756785979406) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 105564659515436) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550758555) (lf 9372062974519473537064) (lf 12550758555) (lf 12550758555)) (node (lf 141302345490653) (lf 1112507868504588358) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980599005) (lf 8707583863400931000346) (lf 16980599005) (lf 16980599005))) (node (node (lf 8412526040113757855876) (lf 139653010145376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 140746616209416) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 9445723845626832846880) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 127554355527716) (lf 286739)) (node (lf 57727649128457) (lf 8265042148516679974936) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 9150620990736868098106) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 9932275724) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3391829) (lf 118761215164496) (lf 14161191059)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 8855473106447699329120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991730552880) (lf 14898937868) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 86871887822876) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 9297933724652820332584) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218653) (lf 806234503587856410) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443416757) (lf 8117288049742616723476) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756950164884652056) (lf 139649654702126) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980025517) (lf 9297996777246626889772) (lf 16980025517) (lf 16980025517)) (node (lf 15504023779) (lf 693629111150673928) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 130852219371546) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3408169) (lf 108863060230186) (lf 10000343173)) (node (lf 128105521160357) (lf 9371657643955939688476) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 8265096218100487585864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 999883785980035084) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 130856648556636) (lf 6641530511650192507012)) (node (lf 96218744414351) (lf 9298185919634883772444) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 98415417589768) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419314385) (lf 1044953867785797644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944730714125) (lf 139648446742556) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 8412616109902717845544) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 1062947929356861476) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956283625) (lf 8560081965106489327636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (node (lf 8523341855) (lf 8265105209906579554348) (lf 8523341855) (lf 8523341855)) (node (lf 1062977070778040484) (lf 84671522357256) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089889) (lf 8560027928508030550048) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 9445723851124390985770) (lf 13355901063)) (node (lf 1342104577880981547) (lf 7379472334386467536924) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1826959) (lf 8855473093253559795784) (lf 1826959) (lf 1826959)) (node (lf 62129856897071) (lf 1153009474127265804) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429708439) (lf 3342703) (lf 8781587036667273412678) (lf 14429708439)) (node (lf 62125695672361) (lf 6641602572536254922782) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426767385) (lf 417804) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056437) (lf 84671925010446) (lf 2056437) (lf 2056437))) (node (node (lf 14832345237) (lf 116559507521576) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 9150593959243499175976) (lf 12416524441) (lf 12416524441)) (node (lf 53332555800657) (lf 13959618640) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114816699) (lf 9445669795834234535956) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229436579) (lf 123159664394326) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575585) (lf 9372080991117006307372) (lf 12953575585) (lf 12953575585)) (node (lf 9076870067985174806694) (lf 7674638242969750470664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956119745) (lf 130852622024736) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 900812293645844612) (lf 3408193) (lf 8560226095687728234544) (lf 900812293645844612)) (node (lf 59926672416805) (lf 7822257242551085383708) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 990885382684229644) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 101715631349909) (lf 3391869) (lf 8191345279398627213400) (lf 101715631349909)) (node (lf 8855301943827497320616) (lf 9150539910550412492830) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709622395033) (lf 806237801317482510) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131109) (lf 129751902421006) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 123156845821996) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001260044443) (lf 7822203208151649861676) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345490641) (lf 1112518864292118608) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249050845) (lf 8117306067439661121562) (lf 17249050845) (lf 17249050845))) (node (node (lf 6912598055) (lf 138553766936676) (lf 6912598055) (lf 6912598055)) (node (lf 1468229558448218118) (lf 8855473078959908634670) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500738601) (lf 7969930263337716285448) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293449) (lf 93469494558756) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 8117459195324550135844) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 7896161310237346398232) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 114912455614601) (lf 9372026955618059157562) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 999880487445102604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 129756331606096) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 9298113862040845713436) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151126) (lf 8855473108646722584676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 17180917772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1270046982634954770) (lf 98966515908636) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1515699) (lf 8486285992607378423848) (lf 1515699) (lf 1515699)) (node (lf 138553297895580) (lf 806234503990509600) (lf 138553297895580) (lf 138553297895580)) (node (lf 974935) (lf 8781370836397368541204) (lf 974935) (lf 974935))) (node (node (lf 106113677910169) (lf 116560715481146) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671697289372) (lf 8265042159511796252716) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1876069) (lf 9126903816) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 9445669799132769419290) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 122057199960106) (lf 1006706695)) (node (lf 128104984289417) (lf 7084306414808068325404) (lf 128104984289417) (lf 128104984289417)) (node (lf 663565) (lf 9371900862525073948744) (lf 663565) (lf 663565)) (node (lf 68727060930605) (lf 738678302235164684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 130856782774366) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 9150666010240467468316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 1062947927477813256) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445818464107210014928) (lf 999920069864292364) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129505521685) (lf 116558836432926) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 9298059825442386935848) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 1071955129014272042) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303956185273) (lf 120956211920916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (node (lf 17114341567) (lf 9371909854331165917228) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148122693696) (lf 8560054950105794822176) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9740205143286557491204) (lf 3359031) (lf 114361021104176) (lf 9740205143286557491204)) (node (lf 95669055742114) (lf 8486276978811053899804) (lf 95669055742114) (lf 95669055742114)) (node (lf 62128917192777) (lf 9372026963314640552008) (lf 62128917192777) (lf 62128917192777)) (node (lf 1648379043718676526) (lf 891802890870751244) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 18143619751945) (lf 3359091) (lf 8560262142076933308496) (lf 18143619751945)) (node (lf 11216124835161333678124) (lf 7895981169550786134046) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103972048137830297584074776) (lf 135802974158860) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056439) (lf 93468018163726) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 126455112319016) (lf 52229017165851) (lf 52229017165851)) (node (lf 11584834533905444192282) (lf 8855464068462118993960) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 70925010313249) (lf 14765416540) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020102025499227619436) (lf 8560289130689348747284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 125905424130181) (lf 136353804124246) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953526449) (lf 8412616113201252728878) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498697) (lf 108860778528776) (lf 57731273498697) (lf 57731273498697)) (node (lf 9482770506747171569856) (lf 8191291205416773091360) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 3020136461) (lf 3211591) (lf 8707854091473201627184) (lf 3020136461)) (node (lf 11068532859376786243596) (lf 9150422815860589019164) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632852) (lf 9372026969911710318676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 11811553292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007061) (lf 3539325) (lf 9445732883612413182040) (lf 119309428007061)) (node (lf 1080969475564863656) (lf 8855473070163815612446) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8265118743802991411352) (lf 1153019920428040206) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566549) (lf 8707863079980758712334) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592731) (lf 136350985551916) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953542813) (lf 8855220876281263800364) (lf 12953542813) (lf 12953542813)) (node (lf 141302345474257) (lf 1112516666074136668) (lf 141302345474257) (lf 141302345474257)) (node (lf 16980484317) (lf 8117333089037425393690) (lf 16980484317) (lf 16980484317))) (node (node (lf 15503532199) (lf 138553901154406) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 9372026949020989390894) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 8560280116893024223240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244301) (lf 8707628904894762926116) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 89070240841860) (lf 3440927) (lf 8781623046772594769956) (lf 89070240841860)) (node (lf 128104447402149) (lf 8265105198911463276568) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 7822320312737077985344) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803273) (lf 738675003700232204) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190675) (lf 3195229) (lf 122060286967896) (lf 99516071190675)) (node (lf 91277957943850287122169894) (lf 9371909845535072895004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571270) (lf 9298240003512342544486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419363537) (lf 999907975236206604) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86871888846994) (lf 116558702215196) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564851) (lf 7379535391378320605224) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1112510064977739808) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023639) (lf 93468420816916) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454617) (lf 136351925076026) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9371846803936382615596) (lf 4362592315) (lf 4362592315)) (node (lf 13134604255219359170596) (lf 999873890375270408) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023808577) (lf 8560280126788628873242) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 7674737340853250474026) (lf 4764852231)) (node (lf 8560081976655523119240) (lf 8264898035527627112476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712327) (lf 9150548940839411433544) (lf 1712327) (lf 1712327)) (node (lf 139104396091565) (lf 891800691847462924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838725143) (lf 3178857) (lf 140753058660456) (lf 5838725143)) (node (lf 8781505959233624260750) (lf 9372062967922403770396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769429) (lf 98416222961676) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445818464106941382832) (lf 1044957166320730124) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805813403) (lf 131951999451166) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 8486457129393218813992) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 16577331248) (lf 70925010329693) (lf 70925010329693)) (node (lf 9187586568371679461560) (lf 130851816718356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371954890327439704108) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118569510) (lf 7674584199774221926408) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358969585) (lf 8560081971703559094304) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205152083657170948) (lf 3522871) (lf 127555160834096) (lf 9740205152083657170948)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 8855401042256591503444) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 999889283538255884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054252200188107210760) (lf 3408249) (lf 8781641085360360095824) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 8855211861385427648542) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509721) (lf 135804450734092) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056419) (lf 8191147080333092323342) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915351) (lf 139649252048936) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 9150666016837537234984) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010214945) (lf 15839158380) (lf 70925010214945) (lf 70925010214945)) (node (lf 14020102025498824900700) (lf 87971265249306) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 8412526040113757855906) (lf 126458870415456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 8265096203806836424750) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243881) (lf 122054918258696) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195139) (lf 8117540257918819696672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 148437156880390) (lf 3342663) (lf 114362497499206) (lf 148437156880390)) (node (lf 11611234469) (lf 7822320292945868685340) (lf 11611234469) (lf 11611234469)) (node (lf 121510330785941) (lf 8486511197877514797142) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186217) (lf 999895880608120844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 119309428007049) (lf 3539327) (lf 9445795936206219739228) (lf 119309428007049)) (node (lf 1532083) (lf 9372026940224896368670) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 1112485874916261908) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 7305604288900155785236) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104910) (lf 105564793733166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980074677) (lf 6862999537914772619308) (lf 16980074677) (lf 16980074677)) (node (lf 123709622460577) (lf 1112518865231642718) (lf 123709622460577) (lf 123709622460577)) (node (lf 115457138711704186634747966) (lf 8191147086930162090010) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503581351) (lf 139654083887216) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 9298059835337991585850) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 891790796242665484) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211535) (lf 8117360116132747804708) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 118758262374436) (lf 286725)) (node (lf 26940786647049) (lf 6420178589958019465240) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 9371900854828492554298) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 738671705165299724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3293521) (lf 129755660517446) (lf 1812111379)) (node (lf 15906250925) (lf 8855337961075482624028) (lf 15906250925) (lf 15906250925)) (node (lf 990910679573217428) (lf 9150621006130030886998) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 13959299084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363716797751741530132) (lf 8264916056523206393896) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 1112511163684077588) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 87970862596116) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342732825) (lf 131953073193006) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980123829) (lf 7896044227642150830124) (lf 16980123829) (lf 16980123829)) (node (lf 9445746396616225063072) (lf 1153051258992459884) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 9445881521099734106302) (lf 122056126218266) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 8191147095726255112234) (lf 1409392645)) (node (lf 97318121808009) (lf 8264852999531353325596) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882211819656) (lf 9372026958916594040896) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8855486620552901755048) (lf 936833390257324044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108257235077) (lf 3277151) (lf 122060555403356) (lf 117108257235077)) (node (lf 131403519221927) (lf 9371954881531346681884) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777753) (lf 9372063014101892137072) (lf 1777753) (lf 1777753)) (node (lf 141303419347153) (lf 1153035862406725644) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 9371783751342576058408) (lf 2023615) (lf 2023615)) (node (lf 1576329145255452702) (lf 1112485875990003748) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 113643749955258445950812216) (lf 7674638249566820237332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1008911880453079192) (lf 136352327729216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 7674512142180183867400) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590881) (lf 90170691190816) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 8707800044979138199594) (lf 13355786375)) (node (lf 32438747504683) (lf 9371702679952213475356) (lf 32438747504683) (lf 32438747504683)) (node (lf 1958087) (lf 8486529204579442917448) (lf 1958087) (lf 1958087)) (node (lf 1135039063399366828) (lf 1044923081459761164) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10671546515) (lf 3260783) (lf 8191291226307494019142) (lf 10671546515)) (node (lf 35737416622121) (lf 9150341752166807830558) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 135800423710732) (lf 66526963769417) (lf 66526963769417)) (node (lf 811091) (lf 1153051255569743884) (lf 811091) (lf 811091))) (node (node (lf 10805813397) (lf 95668786282536) (lf 10805813397) (lf 10805813397)) (node (lf 12953526441) (lf 8265105207707556298792) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 16577511494) (lf 70925010329681) (lf 70925010329681)) (node (lf 8523833403) (lf 8191291198819703324692) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414891845003001860) (lf 136353669906516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806492703664705568816) (lf 9372026947921477763116) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870068535266394278) (lf 7674611221371986198536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751841) (lf 122056528871456) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 8560181059691454447664) (lf 110512261243017)) (node (lf 59926403964965) (lf 9297942725255005323292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788341934) (lf 891806189405683724) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 119307817394327) (lf 3187075) (lf 8781695128555888640080) (lf 119307817394327)) (node (lf 132503030833321) (lf 9150485867354883948574) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762026697) (lf 130853897093132) (lf 136903762026697) (lf 136903762026697)) (node (lf 9224480056518695862450) (lf 120955809267726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 109962706092076) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856939) (lf 9372080988917983051816) (lf 16845856939) (lf 16845856939)) (node (lf 123710025212065) (lf 1112510067527876678) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224719069) (lf 6493992588950267789338) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9371954891426951331886) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 7674737322161552801800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 8707863089876363362336) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1161947396767268868) (lf 3522841) (lf 129753378816036) (lf 1161947396767268868)) (node (lf 89462576903014139050622984) (lf 8486403077401597247512) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 9298194943326812946490) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 891794094777597964) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3424597) (lf 120960238452816) (lf 10403111059)) (node (lf 26941189349391) (lf 8412670146501176623132) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854716052) (lf 9150666047623862812768) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192107241) (lf 15570108428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673615379) (lf 92369446043676) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148056213) (lf 9371720700947792756776) (lf 12148056213) (lf 12148056213)) (node (lf 138553499295956) (lf 1112485875318915098) (lf 138553499295956) (lf 138553499295956)) (node (lf 991351) (lf 8191075026037589147668) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516225564) (lf 109963242962996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16980025501) (lf 9371783753541599313964) (lf 16980025501) (lf 16980025501)) (node (lf 15369789603) (lf 720650709317550088) (lf 15369789603) (lf 15369789603)) (node (lf 2105473) (lf 140747824168986) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 114360618450986) (lf 11074084997)) (node (lf 128104447385737) (lf 6346436651858344083484) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045320) (lf 8855392028460266979400) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1941613) (lf 1044919782924828684) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 140752253354076) (lf 7822122132367603810436)) (node (lf 131403384971431) (lf 8855473069064303984668) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 806222407751811080) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419314353) (lf 1062968266563715084) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51129237069845) (lf 92369580261406) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361316282518) (lf 8486403086197690269736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 1153019921904435236) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956283609) (lf 108861583835156) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 8855401020266358947884) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004452) (lf 8559982879317617229832) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089857) (lf 93469226123296) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 8560289142783976652842) (lf 13356032135)) (node (lf 1342104577746755618) (lf 7822194192156302082076) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1958031) (lf 9150620998433449492552) (lf 1958031) (lf 1958031)) (node (lf 69826572574767) (lf 765702099425329164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642887) (lf 3441009) (lf 8707854103567829532742) (lf 14429642887)) (node (lf 62126769446953) (lf 6862963501421172195358) (lf 62126769446953) (lf 62126769446953)) (node (lf 103972048137830297584173128) (lf 1466380) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2007267) (lf 87970459942926) (lf 2007267) (lf 2007267))) (node (node (lf 990879889489084564) (lf 117659019165736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 16577593424) (lf 70925010313305) (lf 70925010313305)) (node (lf 139654890217658) (lf 8560280123490093989908) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 8855274920576303972398) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 8117360100739585015816) (lf 1908841) (lf 1908841)) (node (lf 141303419248833) (lf 140748226822176) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7379454317793297612932) (lf 3522881) (lf 8117540266714912718896) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 8264979100320919928860) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076821) (lf 9298194957620464107604) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946225) (lf 999892582073188364) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307817394325) (lf 3416479) (lf 8560280160873489334360) (lf 119307817394325)) (node (lf 1080961229026328744) (lf 9298113863140357341214) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136904298930329) (lf 12013649934) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131093) (lf 130851414065166) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 125355869110316) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 7895990184446622285868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 1112519963803762768) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104664527069) (lf 8707601877799440515098) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342766243) (lf 139653278580836) (lf 11342766243) (lf 11342766243)) (node (lf 1468229559387742214) (lf 9150620984139798331438) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 57731139051561) (lf 8560226073697495678984) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326217) (lf 7305676355290286866468) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 8707755005684329529380) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 8265096191712208519192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906183) (lf 9298276008120105762874) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 1044916484389896204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3227993) (lf 130855843250256) (lf 1220629)) (node (lf 61026049777679) (lf 8265105201110486532124) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 9150621013826612281444) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 936857579513495564) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1270046982769172498) (lf 102265050841116) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1564857) (lf 9150368779262130241576) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471708) (lf 806237802525442080) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2040055) (lf 6493992585651732906004) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954585) (lf 123157785346106) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135009372759752860) (lf 8486403088396713525292) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930162520101) (lf 891787497707765768) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841345) (lf 8117540254620284813338) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 127554758180906) (lf 4764803079)) (node (lf 128105521160329) (lf 7379454319987958022172) (lf 128105521160329) (lf 128105521160329)) (node (lf 893021) (lf 8265105225299742343240) (lf 893021) (lf 893021)) (node (lf 68726792429613) (lf 765699900402040844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 140752387571806) (lf 7822230220957885309060)) (node (lf 8781442908838841073806) (lf 9298239962830412316700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106505241) (lf 1071955126732570632) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445818464107210014896) (lf 1044956066809085964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51129505521677) (lf 117658348077086) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 9371846801737359360040) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1112519961253625898) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360920) (lf 122055723565076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15235080355) (lf 131954818023496) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 8560009900915381501960) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638510494949099438144) (lf 96767761055776) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 9740205152082650513412) (lf 3408183) (lf 118759067680816) (lf 9740205152082650513412)) (node (lf 102266259734699) (lf 8855211860285916020764) (lf 102266259734699) (lf 102266259734699)) (node (lf 1513271053890756680) (lf 9298276015816687157320) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1648386740367253550) (lf 936838887815544844) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 48930482233365) (lf 3424627) (lf 9445705857616602398800) (lf 48930482233365)) (node (lf 11216124835161333678120) (lf 8264916051025648255006) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441764553) (lf 114361222430732) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023651) (lf 7674611224670521081870) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 131952670539816) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751532957909034) (lf 9150611973642008690728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 70925010280529) (lf 16577691740) (lf 70925010280529) (lf 70925010280529)) (node (lf 14020102025499227619420) (lf 6051252716781923729434) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953460897) (lf 8486403089496225153070) (lf 12953460897) (lf 12953460897)) (node (lf 57731273498665) (lf 114358336749576) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506746634698944) (lf 8560226086891635212320) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1206988891270258692) (lf 3227975) (lf 8560289146082511536176) (lf 1206988891270258692)) (node (lf 97318390292645) (lf 9297996768450533867548) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262711230484) (lf 9298276022413756923988) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 70926084202577) (lf 891809487940616204) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101715631349897) (lf 3359103) (lf 8707863122861712195676) (lf 101715631349897)) (node (lf 434227) (lf 9298194927933650157598) (lf 434227) (lf 434227)) (node (lf 9150593986187843240088) (lf 1112473780288176148) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7852564565) (lf 5903651739295679725588) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 138550008840236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123835) (lf 9150368781461153497132) (lf 16980123835) (lf 16980123835)) (node (lf 123709890896033) (lf 1112518865097424988) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513900345131228) (lf 96767358402586) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745419427) (lf 139653412798566) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497927) (lf 9298276001523035996206) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500509225) (lf 8560289124092278980616) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260685) (lf 96768029491236) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 8707854084876131860516) (lf 1089541)) (node (lf 97318121824393) (lf 9150548914451132366872) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013001) (lf 8855446067257749012544) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803241) (lf 765696601867108364) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235091) (lf 3244381) (lf 127557845188696) (lf 117108257235091)) (node (lf 97318524510375) (lf 8412724189696705167388) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571222) (lf 9372026979807314968678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507191877809) (lf 1044943972181000204) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102265185861787) (lf 117658213859356) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466535) (lf 7822257249148155150376) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1062947929088426016) (lf 69825498701855) (lf 69825498701855)) (node (lf 2039929) (lf 7674611227969055965204) (lf 2039929) (lf 2039929))) (node (node (lf 864779649745649816) (lf 138550948364346) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 7896161321232462676012) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 1044909887320064008) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 8707854079378573721626) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 8117459198623085019178) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 8486258964412544385052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1827025) (lf 8486511190180933402696) (lf 1827025) (lf 1827025)) (node (lf 138554573168868) (lf 936836688792256524) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268893331) (lf 3309929) (lf 130857722298476) (lf 10268893331)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 135799618306060) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445818463007429755056) (lf 1062971565098647564) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 121506840682651) (lf 136350046027806) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 8855392010868080934952) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 1112507867028193328) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445854497302006923448) (lf 140747421515796) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 55528357437477) (lf 123159530176596) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 8486529189186280128556) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 8117306057544056471560) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 108862389141536) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 92919001325703) (lf 3359035) (lf 129754184122416) (lf 92919001325703)) (node (lf 26941055131685) (lf 7084333436405832597532) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 9150548947436481200212) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1062939679260966924) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954929301) (lf 3424633) (lf 9445723872015111913552) (lf 88520954929301)) (node (lf 132503030849709) (lf 9150359766565317345310) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441666201) (lf 135804584968204) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056403) (lf 8560081961807954444302) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 95669054717996) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325099) (lf 9298239969427482083368) (lf 12819325099) (lf 12819325099)) (node (lf 106390194929471084095537184) (lf 16577822828) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224768221) (lf 7305631313796454940698) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8412490009117514285188) (lf 131956428636256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 8855392014166615818286) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755017) (lf 127552476479496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 8191345248612301635616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 148437157003279) (lf 3178833) (lf 118760544075846) (lf 148437157003279)) (node (lf 130303739125925) (lf 7896107269240841109532) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007239381) (lf 8855446079352376918102) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084186193) (lf 1044931877552914444) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6789122479188201341064) (lf 3309953) (lf 9445795937305731367006) (lf 6789122479188201341064)) (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 12013699092) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114389) (lf 7674539170375017906196) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843072142) (lf 109962840309806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12550774941) (lf 7379508371979579588652) (lf 12550774941) (lf 12550774941)) (node (lf 141302345441441) (lf 1153057309192093790) (lf 141302345441441) (lf 141302345441441)) (node (lf 115457138711704186634616894) (lf 108861986488346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503515783) (lf 138555109113976) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 7896161328929044070458) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404901) (lf 999877188910170124) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 120957285662756) (lf 155655)) (node (lf 57727649128485) (lf 6641602569237720039448) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 9298122885732774887482) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 765693303332175884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3342673) (lf 130855172161606) (lf 10134659219)) (node (lf 15906218149) (lf 9150485866255372320796) (lf 15906218149) (lf 15906218149)) (node (lf 9003002018649834406036) (lf 9372081014206750490710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926083956785) (lf 14496235532) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622757) (lf 8486276985408123666472) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441811996) (lf 1062947928283119636) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547861) (lf 7305631310497920057364) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 136351119769646) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953428125) (lf 8855274919476792344620) (lf 12953428125) (lf 12953428125)) (node (lf 1859683) (lf 1153052358504087662) (lf 1859683) (lf 1859683)) (node (lf 9445881521099733975230) (lf 127553684439066) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8707655929791062081578) (lf 2483134469)) (node (lf 128104984289445) (lf 8855148809891132719132) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747592) (lf 9372062987713613070400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150634525732254580904) (lf 972862187813158924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136316053) (lf 3293535) (lf 127558113624156) (lf 117110136316053)) (node (lf 105015240155279) (lf 8855464061865049227292) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287348821) (lf 9372081028500401651824) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347121) (lf 990910671452045324) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143888236557) (lf 136349911810076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 8265006128515753967656) (lf 1368215) (lf 1368215)) (node (lf 12913288357932668993566) (lf 12013830180) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 113643491687329514818043960) (lf 8117360107336654782484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1008911880453062808) (lf 138551351017536) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611234) (lf 8559955857719852957704) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 7674584212968361459744) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 8117540263416377835562) (lf 10134610055)) (node (lf 32438747488291) (lf 6420241642551826022428) (lf 32438747488291) (lf 32438747488291)) (node (lf 1630351) (lf 8855464086054305038408) (lf 1630351) (lf 1630351)) (node (lf 1957999) (lf 1062937480237678604) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3285391) (lf 8560226107782356140102) (lf 14429642899)) (node (lf 62125695688745) (lf 9297915704756752678942) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287234073) (lf 98417296834572) (lf 53332287234073) (lf 53332287234073)) (node (lf 111830139851395718072385586) (lf 81373390077966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682645) (lf 102265856147496) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526425) (lf 8486466136592473571368) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 13959299123) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114833147) (lf 8560226080294565445652) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517145063587) (lf 138552693194836) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705568800) (lf 9298276000423524368428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076843046387410583718) (lf 8707628889501600137224) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751809) (lf 127554087092256) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 756688309476966532) (lf 3350935) (lf 8117504237917893689392) (lf 756688309476966532)) (node (lf 59926403964941) (lf 9371729701549977747484) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 9298185950421209350228) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 936842186350477324) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 3219847) (lf 8781713142954398154832) (lf 119307280507017)) (node (lf 132504104607913) (lf 9298059819944828796958) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307448473) (lf 140754065293324) (lf 119311307448473) (lf 119311307448473)) (node (lf 2007157) (lf 122055320911886) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 116559775957036) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845856923) (lf 6641611587432091074604) (lf 16845856923) (lf 16845856923)) (node (lf 123710025179345) (lf 1112510068198965328) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304224653533) (lf 90170288537626) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154452519) (lf 131956697071716) (lf 3154452519) (lf 3154452519)) (node (lf 1468229559387750471) (lf 8486529190285791756334) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454227497) (lf 7969885227341442498568) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178761) (lf 8707908125872637149216) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 7674737337554715590692) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 8855337958876459368472) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745161) (lf 9150666026733141884986) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 936830091722391564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 3359063) (lf 122059750096976) (lf 14161207443)) (node (lf 61026184060971) (lf 8855392004271011168284) (lf 61026184060971) (lf 61026184060971)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 15838576652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1270031589472165906) (lf 94568469331996) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002839869819446395028) (lf 7822203205952626606120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160135106716) (lf 16577151002) (lf 123160135106716) (lf 123160135106716)) (node (lf 1040503) (lf 8560009907512451268628) (lf 1040503) (lf 1040503))) (node (node (lf 10625756967207516209176) (lf 126455917625396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 864793395117523100) (lf 7822320301741961707564) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504007331) (lf 738665108095467528) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 7674737332057157451802) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 118758665027626) (lf 11074183301)) (node (lf 101716705222793) (lf 6420223628153316507676) (lf 101716705222793) (lf 101716705222793)) (node (lf 761937) (lf 9150539933640156676168) (lf 761937) (lf 761937)) (node (lf 68727060930661) (lf 1062934181702746124) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 127558247841886) (lf 7822230220957885309074)) (node (lf 105015105904783) (lf 9150620974244193681436) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769431) (lf 806237800914829320) (lf 66526963769431) (lf 66526963769431)) (node (lf 132506789224625) (lf 1071975465952673804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 51129237069837) (lf 94568603549726) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 8855337967672552390696) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 12013879338) (lf 15101321375) (lf 15101321375)) (node (lf 136905641238713) (lf 114359142055956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (node (lf 12953575599) (lf 9150548925446248644652) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 6051252706886319079432) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 7674611234566125731872) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3473717) (lf 8707863095373921501226) (lf 1122313)) (node (lf 1342104577880973346) (lf 8264916049926136627228) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1071978771065127054) (lf 9150666034429723279432) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 792723697592205324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 8117540284307098763344) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 7379472335485979164702) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103971162662587912732344344) (lf 974860) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007251) (lf 8707583856803861233678) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9371954888128416448552) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 14496981080) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072701) (lf 8707854076080038838292) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 126458199326806) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691323553) (lf 9297996778346138517550) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243941) (lf 8560081958509419560968) (lf 62129454243941) (lf 62129454243941)) (node (lf 9482770506747171700960) (lf 7674737335355692335136) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900812294652502150) (lf 3547567) (lf 8191345257408394657840) (lf 900812294652502150)) (node (lf 59926403915789) (lf 8486340029205837201436) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262711230546) (lf 9150666041026793046100) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 70926084202601) (lf 1062942977795899404) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715094446217) (lf 3441021) (lf 8707854113463434182744) (lf 101715094446217)) (node (lf 1080969475564880044) (lf 8855446048566051340318) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903761928345) (lf 1062947927880466446) (lf 136903761928345) (lf 136903761928345)) (node (lf 8121131061) (lf 140747018862606) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 126455380754476) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953542837) (lf 8264925065921484406828) (lf 12953542837) (lf 12953542837)) (node (lf 141302345474265) (lf 1112510068735836248) (lf 141302345474265) (lf 141302345474265)) (node (lf 16980549869) (lf 6494019610548032061466) (lf 16980549869) (lf 16980549869))) (node (node (lf 11745435815) (lf 131956831289446) (lf 11745435815) (lf 11745435815)) (node (lf 14430052551) (lf 9150666020136072118318) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 8707800026287440527368) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 7674611236765148987428) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 8707800041680603316260) (lf 1335431)) (node (lf 97318121824421) (lf 8855392002071987912728) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125705) (lf 9372062984415078187066) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899561) (lf 1153002877057400844) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3277145) (lf 140751448047696) (lf 83418980732527781374738436)) (node (lf 61027123585039) (lf 8855401011470265925660) (lf 61027123585039) (lf 61027123585039)) (node (lf 122610110881943) (lf 9150666049822886068324) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 972886377069330444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008776339) (lf 105563585773596) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 9297942731852075089960) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 1112485875721568288) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 90169885884436) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454623) (lf 125356808634426) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671294636188) (lf 9150485875051465343020) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 59930430971941) (lf 972852292208394248) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808625) (lf 9445705827929788448794) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1543626759) (lf 3260715) (lf 129753781469226) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 7822176177757792567324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 761869) (lf 8486466154184659615816) (lf 761869) (lf 761869)) (node (lf 139104396091621) (lf 792721498568917004) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3424615) (lf 129757942218856) (lf 1237015)) (node (lf 8781505959783715651726) (lf 9372026939125384740892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882073) (lf 1153019920025387016) (lf 66526426882073) (lf 66526426882073)) (node (lf 8892402629997261095088) (lf 1062970465587003404) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51129237020685) (lf 123155906297886) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 7896161319033439420456) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051161) (lf 1153019922307088426) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445854497302812360888) (lf 127553281785876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235113123) (lf 136352864600136) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 8486511174787770613804) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 6493992579054663139336) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002353) (lf 8117360113933724549152) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 120958090969136) (lf 79791760605869319544422404)) (node (lf 102266125508770) (lf 9150359765465805717532) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541540398) (lf 972867685371379724) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 48929945329673) (lf 3252619) (lf 8191345275000580702288) (lf 48929945329673)) (node (lf 11216124835161333661736) (lf 8412490003615593103390) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 119311441764505) (lf 135803645329420) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165847) (lf 136350717116456) (lf 52229017165847) (lf 52229017165847)) (node (lf 11585104751532957909018) (lf 8855473075661373751336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 15570722920) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020102025499227553884) (lf 6272613645666841002010) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 125906229436549) (lf 139652339056726) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559281) (lf 8855337970971087274030) (lf 17248559281) (lf 17248559281)) (node (lf 66528037642343) (lf 118756383326216) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770504547611443392) (lf 8781587015776552484896) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1171471) (lf 3260743) (lf 8707863098672456384560) (lf 1171471)) (node (lf 11879686315) (lf 9371783744745506291740) (lf 11879686315) (lf 11879686315)) (node (lf 121510599237843) (lf 9372062998708729348180) (lf 121510599237843) (lf 121510599237843)) (node (lf 70926084202545) (lf 972874282441244684) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119307817394313) (lf 3383707) (lf 9445732885811436437596) (lf 119307817394313)) (node (lf 483379) (lf 9150666011339979096094) (lf 483379) (lf 483379)) (node (lf 9150593986187843141784) (lf 1112477078823108628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 6272586620770541846548) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 139649520484396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12550840493) (lf 9297942734051098345516) (lf 12550840493) (lf 12550840493)) (node (lf 141302345474209) (lf 1153057309057876060) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 7674638252865355120666) (lf 2089087) (lf 2089087))) (node (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 9372080992216517935150) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751488355205487820872) (lf 8707908112678497615880) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293453) (lf 7305703376888051138596) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 872488965) (lf 3211553) (lf 96768432144426) (lf 872488965)) (node (lf 128104984289447) (lf 9150593950447406153752) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 9150593972437638709312) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 792718200033984524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339626131) (lf 3162463) (lf 129756868477016) (lf 99516339626131)) (node (lf 105015240155307) (lf 8855446047466539712540) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076770979996205891734) (lf 9298276032309361573990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419347177) (lf 1153030364848504844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 102265051635858) (lf 123155772080156) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466519) (lf 8855274917277769089064) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1112518861070893088) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621024345) (lf 8191120062033862934548) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1008894837821505688) (lf 123158187999296) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523358271) (lf 8265096202707324796972) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 1152996279987568648) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743041) (lf 9445723842328297963546) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 8707755008982864412714) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 8855193845887406506012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1958097) (lf 9150593976835685220424) (lf 1958097) (lf 1958097)) (node (lf 131957302001836) (lf 972865486348091404) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10671562903) (lf 3162479) (lf 140753327095916) (lf 10671562903)) (node (lf 26941189365801) (lf 6346436652957855711262) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426865737) (lf 98416625664012) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007733) (lf 1071978764487606284) (lf 1007733) (lf 1007733))) (node (node (lf 10537361557) (lf 138549069316126) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 1112510066051481648) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056315) (lf 7674737328758622568468) (lf 2056315) (lf 2056315))) (node (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 9150620983040286703660) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 8191093033839028895752) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904001) (lf 114359947362336) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110511187370119) (lf 3391803) (lf 130853695766576) (lf 110511187370119)) (node (lf 26941055131661) (lf 8264925057125391384604) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430984) (lf 8412724220483030745172) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 1153011673150554124) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 3449251) (lf 8560289163674697580624) (lf 84122774184073)) (node (lf 106114751783081) (lf 9371720695450234617886) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762043033) (lf 127555362160652) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056371) (lf 108861181181966) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572614550798358) (lf 98967589650476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 9372026945722454507560) (lf 12819325083) (lf 12819325083)) (node (lf 123710025212121) (lf 15973376110) (lf 123710025212121) (lf 123710025212121)) (node (lf 139105067180253) (lf 7969714100451206758426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412526037914533249156) (lf 136354475212896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 9150539919346505515054) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 129751499767816) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 8560280130087163756576) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1215997190170861574) (lf 3211601) (lf 120959567364166) (lf 1215997190170861574)) (node (lf 15906218155) (lf 8265042150715703230492) (lf 15906218155) (lf 15906218155)) (node (lf 121510599237781) (lf 9150593984532266614870) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186161) (lf 1062946276330831884) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7969714099905612644488) (lf 85772107743256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466515) (lf 6862963506918730334248) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 16577101844) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114357) (lf 8117261028144852451348) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140077751713934) (lf 116559910174766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980074653) (lf 8264952087519248678956) (lf 16980074653) (lf 16980074653)) (node (lf 141302345375905) (lf 1062977067421630568) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985967) (lf 114359544709146) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 139654620758136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 8855392020763685584954) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 1152999578522468364) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260687) (lf 8707655926492527198244) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p32261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2862886c7192299090638c82408f071c5c3c1436d85f60db23c5c7170f151e1638b87848e771c5439d47378e2a1cda39ac7150e691e2638b878881270bfc04947398e2a1ce22e3c7190b8d441e38c910c8b971c642e545c38e32170a37bc6f7220d442638c91088b8b1c642e245c98e3217220dcc2fd0371183638d860ca20b1c6c882449b8e36126a251c71b0945127638d849c89431c6c25051d78db2475a8ccc7c32331457626b915c969309f48b246178c2e2d22913c525118a229646388a4a44b09d48b25223865a03ac18580aaa4431de4652521f8e3e27da90ec02d035e006a90dc22f043a05940b0832ca42703a48f9822f043a4744909819ca4330a8c8b0521782c6046c0d18015011a0f3c1ed808105460cb2464c8a9119148563bc8654a42747441e782df065a011c040521187b64836020920ca41f0f3c15482f0a41b010c196520b8b6a17da904c02101ae014a3f6c8670fd901c6119806f80de003c0385207806a474a8fdc03523f5078e115832c83b7078c00981daa40b05b41965203884201a2900c2350659216e188886f10b547fe39884f89023239c40851fd8c5618a42c585ca8e571cac3ec47f191ce1fc28fdc0d9080a014a8fcc01f23d547de0b191d8a3eb0abc19651f3807e47c60158066933f036402944d59352267c3cc89a4893f1c6c23184d5093d47be38d849e901f203c04b88e5100947b60d78256916f237c45b51eb841645228f4c01703b9201e06c805880b7239c403405980b6000402c480991ae2022449c8df112506260c4880f11ca20728f3c6950e621f3a411c867104547960a3850ea3c706dc12c51e1805a03d41148070a3bf06bc0ec43d187a206928eec0e900d120864638820906320c447288449137239c44d51db8e621f5a8ecc0890235475e18e86e30b8947560a481a6a3a7007c02a4815918e2052870ce390aae3a1a1eec27b035e07721e8c3d107ba0cb286bc2ff05fa006a3e9c3c10fa5212e454884a8a97435c870853f0a9643da870d0d721ba14dc87050d78a8215542a690d6a3a305a40b5832ca3031c5c1dc91808f0f1c5c3c351cf8112006a8e6c7410e1e1e44326877aa39710cc83351c980f2471e02987f98ff223943f351c586320c540bf47e98aca144230dc4ef0c351cf646b87e88c371c541a4861b0e79470e38a873ca2631c5489851c1869e44c28dfc4f709e61eec8dec6fd237718748da51b987661efc1f0435785ee042c1ab51b785ee0d5a47ac8f711e946d638a834d0e6d46ce0ae810ea3630c9c0ba51af80760fac03c91ad90ea235c3fe51ab80f2001c087486d90da21bc47951a981e201a242ec8f710b9469e0978ef8a34b05747ad51a39e0a382c0938ef8a3431674372430582f60c128bec715069a45f28cfc71522f9467623b86e4a33703dc03451998e2a0d3437c861d0e6d465630e88d2911f1c3437691130e4e465444748518d2616a23f1c7e310a10c1617a8304a32f1c5c3a38782911723b4445519591ee23628c7c3390e1a463a8c9d18d042920be468882ea32338d473581291c39237646f88dca31f0854393918d905e2344470417b909a236a0bbc177064605ea70cc12d1c31462e3f888e7103d46267cd8eb5024e3f7a8c3c56d0a1d46162c585a69173234445c48d38e2a1bfc1a187368fcb1f9446986c6a307162c2e3484d91da21328c0c74b0f0d214e3f28853062120b646f882c916b23dc45a517f83f6197c2e4517d8df21cda467c8d1119d3bd609a8ef4a2f71c2418751798e2e0ef43c387890dbe0a941965177a2ea380c0948e10a2eb04bc0938f0aa2e71c4c32583e50b750c3e17c830ea2e303c40365027a2de409c1378e60a2df098c1328e7e9fff0e84122874306ab0bdc1aa4fe99ffe393c1338fe8a2db10e46ef516b91ee223a15bc7470f090ad615a8321056d45a62b880ed22cf051c0d35165835e094a8b1c0bd020545860d681fea2bf118c244515d8e36030c231849c96931c5437d8a188b631c545a445ab8e3207dc2c785c4820f16ac36685b081ff041c18c80fea2b7308464787ad1921456618a83210479455e38385a6a2ab1f041d98786917b0d2c11f47e18fc222f28a9c3490e79454638a834d0e7912361a2834b0349121624286cf0919210e4688842848307cc2e4423b84760c5c1204a19869a1cea50aca15143228742538a1ea29f0d3c39e4b49869e1cea59bcb3716922d2c2538b3e966f2cdc5a284a916712cde25784bb166d28565098a1b09522852509c4af0976284a8a6c1fb0b1617128a5c6fb0e69452620391349067239441847dd8fba20cc124514782a2451601d8078a287008c104805490731f8441c5141a22e092289fc8e7106544f6019807aa27700ec89cc29100f544de03d9117a22e20ca89ac03500a944ce1478248a2631be439c512f802e004c896c23300d521c64728870a2570ebc15d5129844a01aa893c83111ca1fba892c03b00f5448e116806aa2431fbc88fc8e50ff14476071832ca237239440751199022445e47387fa904f235c413511587360bdc1228354a227118424951118e3207cc196510f8392074c00d510d83f6172a885d10b1932179c5ac510b8b9e17545ad510983e61712306c1f30c1a0fcc2e3510786620bd40e08302a20b030c24e51038462087c19651018b1216e2390c70d0e4143fe3868711177d) (ReplayFast.packedGroup 6 0x69a9acc0ef061202aa9abc11f26ab006412b5353806a0fa2402c0d3024a021404b8805223e4bc29a8c06900d602fc46b534f84ce243a9a6c08926970d8c08f534983b2077430788d2a68f1e243c183150d961ce28a9c6eb0e4144161f9849f064e171a295c52b22a61b7488253458036435c0fa832ca687118c26b91eea6830ea43bd4a198fae1f5437c8a18a67f1d148db533d8de614143aa47b78e821dea330c7b7077a198415b439f873e0f1a32dc65b0f114cee36486d709114ce625d8724988b31145988b2d0ba22caa622d3390bd6177c6225339989a175462453378bf21f8443c53358ef2323a999c3bf0f1523362b7931e916f1d3c32045b98d12233445b88930b721b142495301a602476290bc13d242d4cbe3518571265d4cc609e850ea65f0f7c39887670fb122a6454882aa54b0084952532d81f203941965241a4821f9a995c7150c454ca6113828305e5059e09e8166a51f1d9c947416782ce068a993c1ab00194c961ef82f2a647200c443523b810a48ea990c7ed110d4c7e3b3850ca63b06ac0e1531b90ea220298cc2d100fa4c5e88f8844a62b056403e417182e24762901c0f1240548c62029230a62708041765311884201ba987c32702f94c3640192b8a5db0364976530b852201f2984c35104994c1e19a8722a60b01fc1458254a6070a4c892523f82a200ec042923e8e97021496b43b98e960ee43c25301876e047a97fc29325fb44dc8f852fb915e1d4a8a0c29322814be601a8021080e45bc92592a4a5ef194c97ac8c910014bce0108033254a1f9c88f92bca5e3054447652efa58601f2976c0332591204e43a8812a47700ec0a8800d24754bae0b6816f11ae4ba619680ef23e54b9e06584a0a403088490040e781f6039c19648a3824e054c29188a11146204443a810f000e0fa2972c1af04fa0772971c0f108454b8601f88fca3eb0aac8fa52df805a00fc89452dd88ce47ba96dc1410112047a918d1fb006a124491852d98396006a96bc153021d4b562b7850ca40b05bc902489188c2124c239888b112148fe91f810ea5a703bc90652d183660cb2967c01703bd03ce07980e106594b3614992812597445c03e52c982b2150c963d2b9258b062c961c8210ffd45c6015917091cf050447352c1805a01a295fc04d06594af60a88078a577021404b52b982b201e295bc089256b00ac23f80f101594ace0d7827503b94ac6149807ca55f1db42408512a55b06dc2c852ab84124522954c0d9254f00cc02952a581a6014a951c25304ae07bc950c3b505714a7e146807a8fbf20e43ef529d8ece44c294dc6ff06861ce2924c02d24914a66248928ca52f16d461b5295853a094a949c15d00f94a460e3801aa51f15dc288528d8b6a0f9a910c71f24414a2e042812b23654a260db85aca50f1a9c942c7670c814a0e1e082d6a503098c8f8527f89220fa28f8c1ab23e149f631f86430ece1aea93dd2290ff2014293cc01903b902d68d69124815f02d400880aea4ef09e4129527584b618fa938c5a50b3e49c2939c5a10b3a49c6288850f0ebe4672937c12b247949b60ae8078a45b053c916526b892226b20b4c03f032205ac0b488d700cd49a63b3863ca24f009c0d58075224e44ca475c28311d5491e14692610ff61fc489f924700e9499e398857d0fb1448689080748e8f1d1c3c5526587721d2c3c551a18b424682931c58b0b8949861469124a4bf0a4c89e48b991720c4292ec6a30b59496e346863ea41f0a845a448eb805a1a4c11282ed241e0bcc15288eb223b03d488e52598b5a190a92bc29f0659495635192538b4618fa928c523249f229443b524d8bf606f42fb524b90e21f9a924c22d00cd491e0028248a3ff15f48ff5245865a490e06280c90035490688f8078a47f20543ff8078a47b0214087523b8ff601e28a0d14100fd48e6383848aa46f0054034523583560922919c35104ad48c63f3887107d148be07b806ea45b0a2c040522ba41a019a914c0332271488e2be84f6a43b0f7c0d25211827247628fbc7310fb147c6149824890d7217c43551cd835a006a47dc86511f545d607188d6a2e700bc9114113810a044a8b7c5b507d5444e1f591018ca6284e464887891fb00b41128066879f0f3c90848f781d247c2476c03300f123ae908806691cf022405648e5803202aa46fc2910ca9235e10e822f06592356022921c911f12a444748d18bb245ca463c25d22dd22fe09591749163132450947118e2244022ddc7110b7516e638885b886b70bdc1ad435385ee0d4a249c71309251df638991128e4b1c3439247298e1a1ca2391c70d0e451c9e38687268e1f1c3c3be477b8e1e1dea1acc2f706b10c0e17a830290df04e48fb486590de2192406c86f10191b1e46f86c690ab237c42a488d91be22c2433c8df111920ee433883a902f219c40b480390ce200a006c8e700192096473882491672344459483f91a220fa457c8ed11d522a647688ae90bf23b442f483d91da20f2420c8f71081227e45488fc912f231c44b489591ae225243ac8d710e9216647288be90af239444f46c791aa1b1a188c8590621215642b83108fb72154188400d8fb600323efc7df0019186e3e4861aa3831c548e051838752473215bc717056d45fe38c917ea2ab1c648c151538e2e45528a7c715229d452e38a914aa29b1c548a94a198e2a)) (q (ReplayFast.packedGroup 6 0x6ac131865311960922880d10100f550ae022806aa8530da41285427807645ba07dc0fb1d1d0556308810680f300dc0aa8078a84b03c403740fb81f6286aa0ec4ed229d506e3bc89baa5571de485840fb81f6377c34e90bd0d6242fc35790b70cce10ec84284070b6a0fac43c88c90ca247a63bc9420801f003c8f451019002232432a4d5d880e16d41f58bbd90f22324328498d80464aaa0e0d10107d503ee22c898d0d5e42dc34e90bd13ca070407d941d136642dc583c5f512a503ee0e0806f1aba40dc4c682dd1d1e1abc85b869d217a2794358941b213e03eca0e89b313e242dc46987370df6076c8068263160e17b45de541d887645faa0dc06f1d1e42dc85e89e5094a453ca0d8c4d172e45fc1318045201a00b4035541ba16e100ca0a4d5d931a1abc85b869d217a279435890bf0382356c6ae82a1053e0a74775941d00de039c8a7909f0e3e27c44ab89b7221a506aa0ec28b283a42da4c6c1c11d1e263422c806ea84700b4959541d8826421401d83fb22de49be43d880300f52cc632988cb9076232a4f2c5b5282926362208eeb0d3a42f435790b70d620704a0e89e5083a03ec4be8949052640dc4c689b70bd6177c4d889b3020e00b413a8b3100d526364a488d30e6e263437d89b124de06fc80649e5a17e42dc84f914f0e3e27947e48559283326dc22e89de93cb42dc85f909f0e3e453ca0c90a908b215d44f25421887a42c2a0ec4372152507485f90b701ee03ec2b6843d1f9242c42a4942113be17d44a754218e6e13b437d89d90bda253aa0fc58b0b8550761fd90bf216e427c8a784030e3e4214022806b005a255c083941b8bda27a2a0cc4fb217e42dc07480f501ee3ce484f91c3090a04dc2a6871f08da318c0cc8a90a82f10dc747541588764212a09c71f136d30fe925805693cb10f461f85412161263e07b91d485cb094400c811e83833a3c50d82e705ca080435786b10d3a42dc85f90bd0876421412085b5134225bca098ddf044a403408389e50382263c8ca89f10f5e17a44ed845d1365504e8a4801f1d1d504695c85490ef20564a07c7ff114a1492a06c121003209428a4c035080e4524925916ea81700fc117821d23a202028eac3d523a950260a892ef0319058604681610235501e18681d882e304fc0b85405843206b40ec5403850e4fa2a00c5a50b3e1b929ffc293238d4ff6216843b0851216e17b83a310b54fee1a080a702054fe63428454a7ef0d8c12a53f58ee615d40a48510a7e715ec9f8c0f703494fbe13e91eca61b4d7401d930d10f50fa62028035092249441f453ed8252043a9f5d1d103494fa60d7836304ad0fae01a83eaa7cf0f0c2ac818ea7cb06bc12853e38b4619129f0c5fd22191b063b4864488eb158c98f447188ea1b04238477d81761df29efc4fd0de611d295fc3350e49488e39892228097012c95f53dd869603f29edc43b087a128a9ecc7790ca14f5e4718726a7ab155422a53d38032004c05853d1841e463439353cf835e0782239c46108e54f369c59092a6434c8422a53cb8d0e11529e4c0c323dd4f1e01a927ea78b249c48d84a912394f0e2f8918ea59f4b3c03353c181aa241a9dfc15d11d94ef60a580aea777130c3768724a77313b48e053b78a624ed61df8788a6f707cc035449da3de110c24e40a5814a027400d524180ca187c215445392d6114c4b24b31805a005c021804522aa0772596d37b1662175c5964d49850619025b7c033248201525b6c4331a911d965648b6d0a362dba395c7650e554ece205840520f54ec683e93af8802422a9d6c0bb111d4eae05f817e9423029c50840c1880a420a05ec0c1017a006a9d4c5df13654e9e21c8caaa38f00cc8e3807a85630ab4158832ca74b05249d1c76b0a294e869ca8e8ea73f165c746488382ba1fd240ac81511054e7682c815d1dad4e6e347864080074a4c45887fb00064e663f880748feb00943fa5397806600ec6ca539588623a129c9c0c7003549be0d7802d03bd31fe219908e986b10e47c44a1f8872286e21990928feb49bc09588150fea01d2508c70b061d28262199090898f1d043db8755115e23e2258c4c7141212c450584af142112c625b84b1187d28262638c351412132461d44c7943e131c50d84c51439131e26584c718fd287e25684b3096a287a456c8f511594e462198e82a71f4e249c6c431271710cc7475389a1264e1e21c8e84a70b00ec03f5383a7063754203907aa7070ffc2068dd2a70325249bd89b4988f10246234b2ba11e057477045e79656179a983c6ef260d4dfe2ef8aac9813177c604537d90ba23a29bdc5f10bb631322ecc5d90bde17cc5ac5379a1224dde2198e8ca6eb0ffc201908aa6e7008c9b8c03300a94dbe21c8ccca18700bc0554deb810e02aa6f3cde72186100c2038deaa187379c861840f1bc9379e1ff840d0812379a9b6c5971a4d4dae04288b0942b0b4c98b912491634a4c25ed119236512ae50a88b1097a12c42558c62897b317425e8c7e9163130c45884b718b1312621c8d5a988f0ffc83e4b2b9656311c2f985e516a9311e5958b5b0bda325a595c5ef0bea17a45a945e79656179c62385eb189d179e2f385f118912cae5978b310bc62caa9b4c439216d4d9e01d83eaa6cb032405f8068a6c71de4292536187aa0bba9afc13d02354d76248935b80760fa2075c0eb07b6) (ReplayFast.packedGroup 6 0x6b40d885caaaab156c22a5123805a448a7f9c26904be3fca788c12702563c42184c309015d466e016919a87a315f41e855538e361c5c29945f98b6a17e2aa8c14701590df60768145061a02ba1b8c25904a60dc41be81a68f731ee415b554f82c64d7aaa6c76b0fb153c601680f529e1552e0f78238aa931c5427b5547829e5302aa2c81125ad06260a981890e95550e00c90c2aa83118c8f749a3934627eca9fc3b30f114ef623f93bcaa7b0a2c332553b810e5122a9cc1b10b211ece1e187790f6554de1918327056554d6046801aaa6713ac273850caa1716d4a8554ad8ce252b2a98c2f905fa1b4437185a703bd54be01580df010e02b2a67c687299d54b61148219065954ae1a8824eaa5312043725527827e047aa88c4912a21549605f832caa4306bca9055238036021c8fa40cf81be021c06741178896006c12c8081018a045aa90c27b280d547e1329234aa3b155c22a5513805a08a4a89551b803207629e7c27b279d4ef618693bcaa330f0c2a4818caa2f08842df8628aa2b06bca8a41e38436078aa8ac36304f60942a89c30b03b1203e069874b024a0214407551182a6148a3edc85f0fb5543e044813f218554360a1811caa170a3c3294117876e045c0bc4f61807e00b486b4eff8a2613842884ef5917e3bd409881371ec13bd645f8ef51dfd4b660eb92d8a4f3004493c550984460c2c0ed550787aa0e5aa82c1630239540e2318482aa030a9c0b5808087b70f6c11882f2a3e703a48f954ff850a53f63b98644a9f709e431f4fdf9fbe04dc78752e3807e00ac8f992e300d53ece142945c9f573eac1318fb2a9f31a8c9f154f782a60442a7ac2a104a944b601f802b225953ce17f82fb023d3d567d4812f1ea953c61148066a9df022409f802f061a02caa76c37b0c854f3e017830d279d47360b291cd22e520ee41d8886860f0c1c0ed54eb81120482a74c6cb0db616b2a73c71b01960cb2995c7192655539612b93ef25111fa63b981490fd1538e2da866f0ef23272a70c0df23e5537e33794dd8ef227eaa6dc30d03b5524e8cb9492a3e30a4c8f843378f4e0cda893c25f224d237e33688dea763107c896417b866a05ea1e3c7a3078d4ebe9d993b0965b10149d740c1881e0302402c021100917662ec8b2ca6b300ac9ac53298d464ca299cc6ed267152d6141925491a307ac468548d84fa52d2897c41f225d29f613f8a7ca8d3129ca464303866a0c0aa02c02d28094fa61d29468a77309ec9f453a58aee4e92295c4db0a554cfe1d2933ea68704b408947c58f8a4ee2508c341142128060619342935327fc4d487a7140153661ea82f2a9af01142099128a9ab0a4c0ac91f0a56f050495b54d3817e05f2a68c13d0a21533e1e182d2a99b1dcca5d54cb8cda194aa64c22d00dd4d561b193550231531e29d9362a98b15ec22f547f8e12169a884c02d28fd180e2c58603221145c620b9170a80f00bca0354c38d4a1902a60c14123b152fe3ef824ca97b10041f554bb8286144aa5cc13b06be059408c5175a97201a48ba806aa973010c020911d11ae01ba53ec35d04a906460c88a7c80b7001c40f805b012d52de2a184910a45477601591dca25300b48945203805600fc90154b5805a08b40d785a303b952ce39c86cd0df652c62e58624a33700fc8cd54af81ee108aa56c5b513dd52ae06a818aa9530a4445854a791ba2182a52c09b0035528e01992b88e9704943a552bb81a6049495d54a18dfa1cd2989c28b2625527e231849aa93b101c8b7549b84d201d2963c159258d46ce14891b2a9330e943a2835511f61dea0bdc30302f64c1aa4bc0890231473602691cca92b030c26b8100a9271e248c083b3072552463a18754a91f04ac0968eb6a91b146c3be548b8dd617aca44c3390e454eee19d93baa90f0ce42f88728a90b45ac474486d88fe14321e3c6e90be21c8a19bc3370dd21d0c1e3886d0ea50c0e3778302a9071f1c1a491309c8f0994723548184de099c7f752bf8dde4afaa3fc22503b951f637c8734a8f723d43db4e5f9ce23b141328e5ea8f30ef43c454778e821c3aa3ac773050a0e5aa04c129281151ce2d1863ca8e31d54965c8af11b547c696591f0a8df079442a546d8ed61442a35c327057551a63a2870ea8cf10dc84c5465867e1c240e8830e86871bfc1a14039806e00e442a434386861ceaa31c38b0a253d7ea318f5f025e3f6aa31c127026a3e52a30c6a728bf1da4320545d8ee61902923c25f248d516e06683f5093d5166208845ea3d31c7c4ef51a9805604028bfc47f09e5279601591a881f74f3407d905d0cce10fc220843d0876116c85e8eeb21624214148913b007620043fe88c910ea47a435590b713ca195c1f68519130245fc4ed51e9a79a1104775843b210a00ec07d905d087e42f414891e8a8af07ec15c5455a27600ec8d6916ea8a7453c8a8806ea8a3200c45551b382ba46cc88c9384a62f01f498b82d2a89f00b4183822903b1187e034861f00cd51360d59132a8971dc437251e9a17e199c8f49100a887050ca215449865a47d41ae8250a69b04fc9a65447886e42a2a22c1271f11510e1b1811ca88306ac126543fa4520a44a1c543d887e42f2a1dc28d253e50e698b82d0a86f1de48805435a58623b2a19c28d05a150c61e08396a85f16d414781c0a47b049491e47dd83560b443ee8846a85b))) (q (q (ReplayFast.packedGroup 6 0x56de219900308662cc4131825b16fe00fcb1580810896053c8169093211e3efc79793f72b6e3dfcb0e9096ac57098c150902cac53100cb0c529988064a62598cb31176f394421990029663111c5db8b7f266a00fc22696291d1a38e47418e8f0ce20ffc2da8b310102112c0a78e8b0a8e10bcb0c8e891d0e58ac9138e92ac571a9c3b3856f0c7a507c6454b3185162cc4b15562988662eda9eccb3124692ede2238e851f7e4cd48488b7f2126588483d8bb727b219bcadb9096a7b300fc225908f0102053c9ec9090ac331244a5b924f25194f662da8437211a0a149439619212d489e3bc922727b12ede848907b0b6a3a14226828b05420a8c81685c9246a20d489f882710ea230421b86530cb24234333866f212e2ed49468bb70896423a5dbc77709221464845856f2c220b6c5db4bb58bca17cc98e45f987fe17e25bfc441160b10c49c341bf96fe2c140df8bb4a72b030c2505335a66a1104b149394ac570a2c15092351cc558a621c9335a66a1104af793ccac2f00fca80911d0546585a99ac441279a110499a84410866589e21b908d2c4b1a8c7d95623888e3a0a99ad3351d095886b0f8e0b00523942b0fc027004a3c5a99ac2330d463d5499a842100de039c151828505d94cd622582330d463d54220844d08663a2c71c85472af23a4c3c485832669583e2da86690ca5486611292e125be00fc90c82a30c0e585a9e9c2a3054e039a660c02b04f253d46418019036e4f4cb074c85998232fc1964c83854249da5a3cb47190617c464255cb805a572ab0ec74b0ef21524b0dc81111421492b0cc7790a92489c328560fac1e190aa99d2df25c21dcca995613a96a584c96f53358cea4cd27aac03f054e02041d882f09b0704d47aa4d819b02360c19655b182c656c2ac8c0632b21585e01f808103260bc2b0ac3df0aee069a974c14b25693c06a7092e89a63049c0988f009a3f34c41318d2a9a3b347468f832cac27111c2114f73824e04d47b944e18ee652ec2709014aaf30a14abc56118ade1d9c3ea4eff82961dcc77f55b7850a1a9cadb53d38b5a1c2438393d2ac1f0dec1bf80aaac1b058c09d811aaaf31a9cae6544b81be01a280ac7732af13fb601f808104f253d412983b700264d427aec76b2af11d8e3b1944a88a7114c4b84f07a02a09bc1338fec9df73c1c09881271df53c1e7ae812b1e0d582e13b8252ac132a1454185d7150d581e23d808b015958160a287732ac9173e2e79366a2e301148b851cd828e4732b01c223042e0cb2a14c29f2851580623f93a2abe715b4af955db82920f541428773072e53fca3294d8a20f0c9c18b81008f8b1a8c17695db0c8216743e291070c5157fe3b491f696032c040df8b7cabfb4d140fc832cabf7106c22f55f1862e57c2ad0c1db24f25682172c36305c957e60a4836326ad57de2b6845eabeb011420991dcabe7107422f5483850a57528e0d1c12906069aaf8c315057557be11986a3050a5362af6c14507aa069aaf5c491190315043bc8c80abd31d9c2bb87d48d830a1436054b388be573c2b9843f296647f2af3c1b304b1579635494fa8edf0d8c320876f29c9461e23f9186abc73f840978f62a7db05449f64f739ee6098c7b5503fa092098c80e5015a07e098c80a55e1853e29f2aefc0df245557767d882631f5156562d19594a6274c4c89e55db8d4618fa175c28b04020baaaebc0af06f6095c00c95d6abb305749b155d7802602b2a7ec6a329f957563b98642aa7b05648a252d3805601ac969806ea84b0d3c27681008df716cca9e41dfa5361ce437d81de85531084a1242a5854a0aa2ae9c41d2251574609f91d8ab9f1c6438a8628a3ef0f5c8fb55cd87ae0bca971c44725c5572e17c82fd03b15726358957aab8f0a7c1e482e8ab8b1074a12542b882650aa154c2a906594d2e0a1934aab8715cc3ea55c1a2621ce437e8512ab7f0f4c178557d883655f2adec56708bd56ee1139520aab30be4aac52a78fda4a9aadcc123023d56de1eb82eeab6b1ddc26a879b0f42277aad9c3df04ee0ba2a57c067295e01aaad8c13b033956be17d82fd04b156b61ef86b105dd45ce09c9172a7a30ce49e855ab802e004c034522f844a48baad4c8c905164852ad3c04507f1508e1129422ab4b005c47e498f8ae2263aad1c5750a21472601991c8ab430dec08f559fa5ea48528b9c08922e5567613a8256ab37106ca62407181d201c2accc30b0095565e2ba91e4a39b05848e655958502536a8e6c147005e484404491ccab070f54ac155938e2a1c5c3eb5591a1ae4472ac7c1a7017e068aac6c6b12b1516c637e84e90b61562e2bf845eab13107c22f55878ffa21d49ae5585883250aa8b3c0e922cd560e14082f2ab0318ac314858b0b5d46760fc934488fb11f48ce557f824e054ca8c557d8d5655ee2bc845eaaf3050c288550f861a543aabbc1410a250c0618081d8aaeb033c24d8463028a54baab9c5432a2155c6093818aaadf00fc891556d86c64b6a9d1c14b274555ae2109122aad315f43ea5567827a0472ab2c57108fe14520d0c0ed0ae2051c28a81a1070a02baa82c13d2a09558e04384a2aaa303b423f9550aac3082c8a441b18362006aaafc1fb0b9122b609392d68e1f15c40cf455d8e1e22b42ae53bd81e24ef2aaec0f108fe13e2aadc1490a29045600388110229556619e832caaaf) (ReplayFast.packedGroup 6 0x54465f4ceb99e20a3c1488ceaa9fb1e2c3e74d3380c2017400d4cf199e20a3469954f585fa0bec12b54e185f60bfc0904cbf829e0bec17f8121197d52761419406a897053ca75540b85fa0bec13c8256a80f0894ae553d3886633329d0c14329e54dd62758104815b02b41a080b2871b0a1411385a329f20e340ed53519bae10246ee5337881a102c84e436781120d9ca9352eb82663a2296fc2a105cb09dc1724053a5be014c97152df9f7e014e96f8433022e014c6c952df80a6045c6ea52a58482507c2d581dc80a7014c9c692a50866100474691f71dfe21d42178e5111023a2414192df250e3a4a952c053271a10ccb129207885e3a225dec4311d1d2dfe2da91f70cde158e3bc8bbc80a7158c9c48b7f0c8e00bc1418e85240e4a9484891f710f61fb421b805302964232903c28307c60fec2039091044e1a8c2d181dd2aae1892029c01f061a00bc01a920700a6080406888e591ca501a952c2272b293d56a7c85a30c56542494e4b7f96fe400a2b1d2a51d0a4a9408b8dd50ac64a947df8f2f25f242422b1d2a50ac64bac7aa93358506168ca7e52eba40a4a9608b843325c64a946c98e8d25f2382a952c433022e364c97184330ac64e842008035050653e470592a50e7a220421792df1d121d9c74952e3886638e2970c7310d5a0f5caa652b58ece19128fbc0352939282e0a9961b0e95158e5db9621022e4e3c95a803516fe10042198e0b1c72034c61f80531d1a1cf43518881085e3a2496f8e930ece158c2b791f68ac738e470580d308020f8c07f84251d0e155c9188a0b0ac63a2a96fc55b0cea115295ac117247b3754916c4331b25486624893c70ef2484e43b88a50a41424e21b8fb321192dfe5bf9093022e37547428eff2c4e424277fc0231dfd481621b908ca25b0224a934f0180463a3477fc20922910fae2da8669080e08242cb933707d530fe2038035041230fc8b74c4d887210d47444c3d8672083a172c14305c9045e7808117089a0b662198e90822f045c61e8cd0822f045c16c8f61022e4b84223803f2a020894016911d24321104a5742d985b238e4780845105b244b4626811725be3a0c77f8e8ea3e752d47474c4da25a045c16c8ccd1e0211449708e8f050652d4b098e8d0b6a4f4c626512d88623c0616c81171e023a14a6b8e829e030f8c16c811725be44b48f98f00a407204491e51f3822e00fcae98e84a25b045c016803f27623a1277fc4172c250b662198eff08820b6286cc43921093d5621c90929dff10e421b8117007e3bfc7aa95d3212654cc8464f558b9a0f8c08b92df1e0311042114eff822e110484894b5212533063f085fa98f71de45d94117822e334408b8c3d8882230e2198d4c89c310e485e4117889a045c7488441089a045c2199094822f045c22082df96da33320c8c7790a8205a62488526822f06440b48117088e0b7c74144d984f253d216fc19102d2045c2238433088241ea126c43320f505a6225802b088e00fca8080e923ba47cc90988d7281605a416f9575019e13640d2416f8a8631ea0b6c433086e436208bc441022e38e40c88447089a05b4710816f2406112c9718e8d1d160904742854702a619c42da8c3d1d262c142178e8f1d121a9c2b78c8a82df3a1471c803f1d0e138478080810896053c74588c31d1a08cc7aa86a3086203ea0b6ce51032205b4901920525c505b601f844b1d160224742802b1d0e1384040814f02de05b4975801b1186235c0d481b31d1a398c126842f296e3a2445092db227e4c22126c25b04ca0bb43518e8e822f11040c8802b007e09341508081022e06cc9758b050866424c7df8f7f225a03c49018cc0849b064401f8b05086610dc8498fbf200640b484681ab04c609347bf912d1dfe2792896c4332116112c84784910a86228c1fd8403225a4de2126c0890896530496d8141211e053c1a892b5049a422c41b9227914a52da902c21d045e4814ae84f01807e138422580810056111c9a88179084608cca704c7b892231ea270c02b088e00fc15182a71e0208cc46b84232895064622084e1032245d4742842f131e3a228bac433086e263c8464feda72241ea625c4331ca106460c88b9585b210ccb114b318d4e57a216cc44720f506462709335089a0f8c0c882a12816108c03795b31fda1accb0b419183222cc42da844b007e2e5433884331cae0b6472d4b95a006064659884e108964cd401f8b95086606447974b958b6a3a2c7428e870ce20b6629f8491253221e443b88c9114a194c916852283230f8c211917526ea112c01f843305b2423c7bf908b0102502c095849125ce064403742d98b6a0f8c01f9501089a0a8c88e85c900de0b641708b951896098c338902ca2eb00fca80917500225832721c0930dc2170a598d33526f1138622084472b6e3a0cadb8b3104b62dfc99a8e851d1a16d42708e391d1e313601f8081029e112c338842f1d124a1c7498e8b187b151c91348c387fe5862270d33516fe2cc4adb8e851d1a19c42da825b05160a8c15388c301ce382c71c8e8f0ca623042708a0d88963a2a270c811085e1d2c7448e2109c25174170806e91870a2c7428e8d0ce216d45068e3f0ca6230c43a92990896390a506c3e3089a0a8c2e48e851d1a0ffc33885b51d0e382c74784230aae03545068c4b187a1a9ca0e8e930e3e313240bc8171155)) (q (ReplayFast.packedGroup 6 0x24642e692bf094a027448d93c526720fcc48f845d084502a649380a112264c1c2e692bf094a0274054891b26724eec25f891f11fe24640eac45d00ca10b2054c5cd0e0e02a448c84cb0bba23fc491834b03a902a625280a911fe132425b891f123a11741f7842283ab07cc301858b10a208e2054c06502aa08ec354842c814302744938709014207541fb85cd067e5194a6e82c10e4a08f45088bab01521c1447f423d894a0cfc493891b278a4ce49dd84bf123e23fc48c845d00ca490404d80a3047a0fd41cdc1ed00350b0648886bf0dd224a41c2837b0716245c48a839b121e0b0488a886b07891c1626584b712322474a2d85ad018f163400d40a18e12027449381d1121a031c39187290dd21bb42528929123618dc0508705123212cc262891d123e118c28484868e0b18448ab83f18dc21222063c09d124e17342fa85df1232248c2c580c7220a455c48e863712521ba439284a5095e247c22e83f10845031e493891b0dda1c9425293c507e6455406381fd25b10fde384890d013a249c0ea85cd0bbe58e20eac7230e521ba43768929123618dc50888ff0996055448c409d924e249404e890d078e2a7ca4385f11252244c25287230e0a1bb448d81d51422540a0eac4a50142243449281d5121e0b2c1c282f320c21dac24240a1814e028447f92d9099612dc48c945b12390276493889b12264afc98384a50b9a17bc2eb8919124607cc8aa858b07e60fdc48e93c5096e1c1c47f85ad06960194887809d22c5226ea32870903a2226cb1d87230e521ba437684a51252246c053950391fe132425b891f123a1424a81563b8bae58e6491858b0b5958de37585e30e45226e2e687230e521bac3768921123618640538919099623fa0c7c18f103e226c2835635845a0aa2b19c6a528b158c61869404899b12442a084ccab8307bc15c55458e1607829a8c7670a2937ce1a495c09b9b008c0284dbd9b9a3fec9a88dbc9b9b373483882051be5373610382091b9954462cb90a6a2d30a4c509400782a6100ca8891691142001caa2562f8b1a06e2b16d3fd08bd589e365962695c72be4571864d15f9286650c82f0ac57176c5aa4b53ac5658b45a985d116ad58b62f585df192558ae2f885d70bc62d421cec7450ef50e6e1cd839d12f1589e36d85aeac430c8418a8236a46b0a3494f825d246950be339942ea637234c27c5231803e48c288cd28b22324efa813d31b08a91c3e07b870e9fd31a84acd40e780de01ac02180e697771d0c3a9937d236d182630482408eaf1d5c35f875a8e8f0be419f832c832f0ec40cb817c877b0ef43a346018c02498a5d5c0a122f5152e3e08788860b1bbc18293068a73145c2a5853895ab409c7f44ad395a62eac56a851f17752b4eb108ad30a322b7ab10c51b0a3a2eca660ccc110f144d601182052269571e10293518416402a99bd33726a156ce13b95c6834311fc0d0480f8042203a9aac27f26a90cde1cd8336a89b0974a26460f8692183a061c4db01854c060449300ab3b0e94ad9520588664812360c6a70d8155960d7959ca9f3051cab240cf8082033a96ec28329f10f1e19c83c6818f031c96e537b83fa4dea2b1d1f70b6a158ab0ecbe328f2323a8bfc56d22fd586e914829125ed4f1e20293c6ac33100ca2a4c3f804630fa94bc49108064a5ab0bc0d3276953ae0ae853f10b50da620b89e482e705cc1b494eaaad30f7cab45613808a448a02ac023040a0152b06c81b02bd4dce1029372a7c309ac0e148318ce620c29cfc11306a24fba901d2030ff5197e32f93e0a73b107c355958a942f30b450b84cb18dd48de00892369fe709b47f951ed84f647b25c7cb8f172e12a45c84c5d92e225d4317896c9427509c509960e98b34e747ba4c2fa73e3942614cc59185e30a42628c5c985f12b42578c2eabd3004400a806aaba7005c009806a98c709a4136901c98b3316461584b318c5572e744846d1c15466e07b841d0af601bc8cd8319069a13e427b954b88c64f6aa91ce83007637e28cdd5cb01ee1074037857b08be0b840f7952329ba466caa555cb81ee1074037857b08be0b840f795230d2e110415c554b887e0ae2a91c3af07764fcaa1cd43900f55376170954aa957150ca5553d78cee53729dac15923914d6e2028035278e492e9259208a4a315243bc8937276a278a927c47f0ada05042875169a4fe493ca5b50d587fa4c32613d169028e55d41c2956498430a4416945c7803e01d22c7c1f70b1e171a60fc1af2a45216e248925126b502e605c84cb10b64f5a307c7c90c1e1cda54fc5f1260d0d1e276929a8187066c1a380c302011716302873523861b3418b85c48f63183c8a547ad956e2acc3cc8a9e8f3f1eb43d88c1f0f3e32423d8c79d0f62309a3d6c7ad0f561e5c61050cf805e0c340f04539a19e43c429c90d4a1e7152c4e589df095226f24d3c78f134d4346ada89e2a19f14ec2a290ce8aa3152c87990d10aa243aaadbc327062e040a7efc67922723d3699184549c2b38547ef8e449c2b385475a81311e99385609981351c2956ce3a28354ab2b1d9c9cd409388ce031c0495575828e03b423f80aea46b445c91a4cf1850a33c2aadc7732ab5555e09e94f2aa9b175c2f88952aa670aec1745527881a450aa84c2fb05fe058c09d811899e30bec17c877302920e52418d133051e20c41684cbf9972) (ReplayFast.packedGroup 6 0xf641e687cd07020d040808623061a2eac39a900b070641341b7912d23112eae38c8baa8c47188c9958baa82af25744ba896112e624bc4bb89430dd21e3c0ab54a5876252940ba4e47875e4d12719ce471c652c96592824516313db64fe895713d2467431a81bd1ed9540ea45895d07422582a6ec3850706144a0cbc3b1032e529608b83e0a91725744b8897512e625dc32686e90f22131a7f9cff315a906d617c9559241a06d400d5477873655641e48238a09b0e141c1904d03364dd4289545bac420f829e8c21903594f16aa98d10a09b0e0c1c2851087df41d4826825f07dd4eee18681b9096d4dfe9bf8937074626529c0c6031d114dfe49b89e113be26544f1810b0dd21e3c5dd53758682029c2718100a68300b4891c00f00d535f6116800f2245344638a871b126a34446be9339a57e4672983d00b231343cc727d1891f0e04a40978e448c1b364473e82091c9d180e301860ca5f7467495f8f51121a246c48f8929124217ac27e90f89ea33d44097812d1c2d3d4675c812b1ea14afe92092910216247c3d28928a52326743d28994a48324dc3d2893ea33b249c4cd810b1279463648f87a5124d45ae47788e911ba21748b5933f13fe278c4ad8a99139145ae4cd894713262a644ca50f3921a24840de890ea1d73a247eecf83024e3f0a555cfdd1d66049c7cc454d8a9a14dc7604a9d9c7204cc70545398a7224d4879891f0c0643aa321c3850702190a546c19b0f9a0f822aecaab151a13f454e451d8e8214741d5855c86af0e8c1ab48bd8b9a0d0411c88bd00c3018402e9290a2c7246c3768926a2bb00fc040435b8a2e4e5415141578e860bdc38681e70672522446c885d11ea214ca3b87b702ae056c7ac828f06b5297e5338a630f32297a644c2bf12190fbe52c8a4d14b629245238a57145a1bcc3c783ef11b2522230ac4ef0c2a0d0a633c6ed0de62ae2572c8f527d12aa615f8ae495330ce499c4a838be25222514c4bb124d288e25f872089932ae45148a4315321324549488f9506288a2f6c90d111e17d42f68aa898bf25944b985e912d92a064f589fd0bd226e2447c88f1501197e32f84ff0a06319a32fcc5f0a0a3222301c1230cbe180a59ccb390a0a2d327cdcf9b1f2a1c7c7cf4aa58f4a43c249acaa513ae250428c893493af146c28e89d6a2af064c1d881788aa30ebc0fc95588a7314e42a84a258326289288ac45d16b1443e14e95e694ff29fc3d1878f156d0b6e3d28ab483bb026c05182db075e07720f6c44b02f107761a0955903da467417641ad835a0772573c919123612fc4934ae583ce4f423bec6351251147e2398889111645ac46d851f15ca2b9c3c787208a3f147c3be510ba66e4242882c8d725a52a964f189cb0a3e24da551c7150e2e1f3a315c5a30c5529fe55a8ab90f2e2af23d6c7ad14fe1ea43c88aa494ff2ae43d58aa294f729ec54484fd14fd2d5e9028eb294db377484184012121176653693810bb217742fa8b56988b311464a8a3d0bae28fa64ac5f126fd31165208ab30bb62aba512c3b114492eae382955895072a0c2ee85f514792a0e51a85df150529be53485dd14dd2d6e22d8b598a261612234c4690e9a1b925aac71707665562106c339041a46343924b538bbe27ba5a8d54d12a92a7e1d7871903f6556254dc5db13e129b69c085d9193217845ad4a25823e05d2511ca87148217845574a0183364dd244dc9b70bd62522447ca350bd62a1a428c851188921ae21d85c290a321442e985ed0bd22d62428c8510bba17845aa485196a217d464a484f824e243a3f1c13503e11d6e5368a730f3229da382c1f70e091cd65a9910b192e58ac64a470583fa12da377ce890d7f10cc846465f8a0a140c4de42a38546197c54a851f1549197e28e851b15350a8e5128a230a3228aa024c04905460202306c603123e13f448d46039252271c27f89e08a532c1407d44cb989a03ea264c0bb0672223a0f8ca4f14b213f452641ed86820be419688d72b6e07c40f684b7814652921cdc1f107350fde457885f0dd21d0c3a9826506a90fd63a183a50f6e526447c826125f50fbe3a2885d11ea56741479340878b1cc4314430381ee4c42160c3e30b6a124420185c9272a30da11ed11b103a52aa0eac48f0b66569a02dc1592592016ca5541d382a624c20e4c4052619001e2a1800681531cd48a586f90c7902860ac930a813b249c04e89210dd658dca4587250e46249448685cd0bd2174448c89230142129405488ff099212dc48f891d08ba0fcc21140a9894a075448f84af123a0fcc50040a1894a249c48d93c527760fcc30688ff0dc24f2204ec927013a028448992bf260e12942e680a90392246c9e29339277612fc48f88ff1232075448685df12460fcc29493948393072448c84b30996131448e88ff123e14a48ae41c98e0e06ec2e684a5122608f449185df121a074c0e482c10dc2122418188ff015612dc043891d07de127a181c4a500ca0294216945b08ba2474257891e85831c1c0dd89130dde455c316863712520c0c3f188f30eb613ec242848308ca430c03293fc847b129432f858b122244148ab891d0c7212bc25b890f123e23fc22e8303085a213c0278065105e24340f382bf041902a649380a112264c1c2e680a9121a177c491858b047a1c1c2d6423d924e02844899307015224342ef89230bea)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc459878f0f4625dc4b8852b237225a41738461128611bc19c888b11b61c9a459c8b312e51b1610d817307020e0c1b783850d8a07c462f916b12e625b44ba8a4f92d61e94459c8b32a991b161c183850c061b12459d2cb22a51f96839826723da408a3decc631ff51bfe11293408d8b413432190a904de099c3f290072062508c51d459b91c2236c459888b0b361b1423746f1a09a190c1c0836f1aea3f84aac81311e9e0c3459c903e8b2b1d0c1ab937d2921086e0b9904d0c860e041c1836f070a0d0438a86ff0f7a182c27686030b2a03f418783d503260f2c1ec955911a6086c93c81190fca1bc2444cf4f291e3e723f2d0a904da415a378c961121e24bc0858f828b2b0e141c181730f7a182c276860309be129438a904d0c860e041b78095061a293c4b4896d12ea25844b3896b0e26118437882f70e864f7c80390a9111216543f24a4f861a4134321838106de318c5278b3916aa55641d883c90a6624d48374a4f861a41343218ff3207e09bc51d47bd82e6182c0b9861a8f2707c45278a5914b61e4c87b461b86821bfc078830f0e2a0e0417c861b2682234c1e6952c8c370d040788d7d061d182e37f871506820be41a1873907b20f3408081052ab208849694173a09a190c1c0838306de0e141a081730e2a1bfc30d84ef0e720d0c3c683d907ae0f343e587bd0c160404aac830d16724e047f981f112da25d44b0897712de25c43788183874a1924263417387060e140b984eb0c06060c0b984dd09d64134572841d0ddd2b9651d83d5068203f4186809b07020e0c1e4904d0c860dbc1c28ae516aa55643f18d7504de336a572c11f167207b43118a5104de40fa528ceb704ca39aa0f6c1ed144928ee1ea834101fa0c3404d838107060f24826864306de3ea4694901d1cb2556408f8b391ed63fc4093934e87bb1c6499587351ae5060e0b984dd09d641341c183850c060f745aa818303260f2c29989351ae255620c1c38506de0e040b984eb09ba0e0c30183dd16aa1f8c0c1904d0c860d04631830d01fa01942109279147655641d883cd0a6624d408c92fb1f3128ee6ba826d19b51f8e4b4897512c225ac7b6954d12ee23a428c8ae487bb0e141c1817309d6180c0c184dd094a4134321838106de0d0419087e307c21e341ee8c6312da25a44ba89672a9a118437888ef10ce11ba1eec3dd07020d0418681ad00ca03f23f1c385070605cc275860303061374826864307020dbc0c986231d1209b4854462392d225d44b08973121e259c4b5892f0e861e9499e948528d1163e5ba8a9f177d0f761a080a300c603f20c1c17309d641341c183850c06415a0b9d04d07020e0c1c283410c4605cc0c18a011549060e0b98623209a0e041c1836f070a0d04032818303e2066c2c28101083e11741ee82ed153e1cd46ac81dc87bb0d041f0839907620ecc1d794970fc5060e0b981830c464134321838107060e141ee9073154a066c2c2845d18b90f763118173037a4134321838107060dbc1c2834107aa040404d830d023e0f742c28aa487bb107c7ee90072152544452841bda09a3a220b9c1830c4641343218385068205cc32f8a3b00ca018c2c783dd1d7239e47538eb707aa18d40808e41061a156472c81bd16990f76826864306de0d041ee83d5079204041868b9f04de35d481f910f2ab12e7e694901d2ab2099c8878ff087bb0f748394a3ba09a190c1a08103020a0c341ea8ffb20e609bc73c458f8c46060c0b9865f209a190c03280630b1e41cc73c83dd84ce09bc81183dd1ff5163e1a08383209a188c0c181730cbe0f54080809b06de047c7448fdd124105ce826864307020e0c1b78341033628042c285810202019420f845d08260c3451d83e115aa0ebc0b982510b1e1cd49834a3b85da2a7c39a900b1d1a09bc85b465f87060e14301455d8cbe15720c1c623209a190c1c08383070a0d040c1819b1f2a040c1868a3a83e307c45cf918917712e7e2828503173d3e560c183cb0326066c311838107060dbc1c2806500c63e5493c81ad02323f6e5aa93c52ab13e561c081830326066c826864307060dbc1c28f9494773f6c55244fda1e628ec28184fd146d43ce5a08b4d09fe290a552c97512e6180c4b5916b15493e567ed811d0c062584487892f22d6042c7ca4fdb8c06318a7b6c7a50f262f220c1c2bd0c464134321838107060dbc1c28341020204141f0809b061a01941cc83b107660ebc08c81831eda318c30185851eb2107c22e8fdb191224427edc5051c9e270c2f189be9eb3256415f898898c7318caf341838306180c15e858508ba1f8e4b88973128617c40ab41838306161422e948a83071f8c4b5890f030624ba3f1d16b1fb5188e826864307020e0c1b7838506820f641eb8101020a0c34032862321e62d543df8b390fc63d647f986032bcf3adc1358e589eb3180c62e916b21dd1f8e1c08383061a0dbc1c28ad5225a3d64b1087e32bcd588656a916b20d93d667db8e371eb204bc0f850f387020e0c18683d707b20dbc1c2860321e539361308e4cabcf39dc71b854f15aa07c45cf850517712ce60d9825694772ce451d518989fe2e9a879d0f31d6e396473c8ea704d645aa879d0f31f6e3f6c7d4826922d725ac4b984bb12cd43ce3c6918921e6049c8b5954d04de09a4839554d92ea25844b986e92921462621c901c8c47) (ReplayFast.packedGroup 6 0x2aac29983b308921e12243c517090e2b4a249c4930c6240fa249ca511cb1121e1d9878688a71c54030809b01460d0410d41bd80c2029c26f81bd08a602542528383070a242c48d8929123a247c05d851b0de62242229c38507060184053860284370ebc2a89344837b0dbc1c18061013606b6512912d0896455a030c341035a004c8bd861500c213a427684df037a03f20f1c6c51c724bac70541cf9dea27e47148e11024a39020dec383070a14540eb94650e2a0e041b782f900d6039caf48043007e15441d883b3079a0f2408c93e511a6168c0de8ef513f2086a0dec5330a2a0f041518793037a180c0e7821a837b3f9487e907721ea154c0de41ad80c2137c27684e9094a004ca32834122f61854384860f0e2a0e041c1836f070a0f540c983cb07b2556446981e50b9a17fc2d181ad0a2e04748f6844b08920ad40f1890d121e24a4485891d123e24944918911059602ec3d4864b0c6616e20f1c45f0a2a180c4448e89039e25d44b5897108a61ea486e41cf84da099c81141ad88be0f641ea8383070a0dbc0d681e3039d0f767108e89025a382a0f1c5150c06047444483dd03c63d447cf43dd9276277428d89d083c719fc33e9066839f14543018b56835b0e0c1c281ad0a2a180c85241ad9216247428d891e80c3004c30a860a80270d0400980a700c213a408083d92535018600980a714220e041a0806107aa03f4080802d044a139c8914061802628440dd80a70c860e041c1836f070a0d040d6806127f603f425284e309ce135c0c0819307b2073a0afc0bb0a36057a0e7c1cf03c627844ce893f13aa0b5e28d810b074602ec0afc15f10362064449885f09261b0c1ab41e38a06276449b896b139626bc4ca89df0dd618d408583a30e2602ec2f482f70e864dfc8db8b5510c2079444688550b320ce42c4894f03e6276a0e7c921121e24a4493891f0c6a1e9421b8ec480c30e040098a11014e1c2c826834105f2071c0e7810109ce4d0403084650915073e1e580f7223a1b5c24341c7805a4f420d6c01314224134321836f039e06b43f2826d04be47b482441ad802628441c0836f070a25b44b981c7128617ac16b81ad005a4fea0d6c1c700262844826838106de0e141a081ad0bda2d5438d832507ba2a343f141c7870225b400980a70e162844826836f070a071c0f18c5f05ae4fec24384651a650b5e4b9855d12e9078e273806527f5073e1c080131422029c8268643070a0f041a080d105f2336c75b8e790b3625d44b689730c5e073c2f6820105ae212439e81e31d6a17a462f805900ca36620f1c22d03c60f2c07e45ed870225cc4b6836f070a49e40078943035a391c2f58b552ab20e641d883cb0242055a0e7c38112e625b41c2897500262844826836f005a073c9fd8d9912861294271820b149d166e82686431d6e166c1308e6a8b37004c508836f23d9157625284e3149d13fe3d2896a84372d5473c8e6b1d6e336c1309559076214cc5698eb2837b3bcc7d0904f051a50220b9c4ff14f5030e9c18a6c802706f400980c30c860e041c1836f070a05cc10d912d1c423a3c094877d0b35086e1c181bd070a24844df850513d505ce4f480c31c71004e061904d1d120e0c1c083850b360d044f4810101fa25940b98383070a004c1d8821b0bda18d4319861b0ab917b64f4838301860e14364421b87060dbc1a0821b022e00445124013868227a41c1896501860e1432f8013057a17b4364ca9d125117b631a86330ea217b430dca8d18ca141455345ed879a392c70b81331241004e1a08173018625944f480fd0202186c2f6875100260f341e4906080270d044f480fd0202030c0b986431ce60f5c0098ce72ab1004e1c0836f07ae1bfc10d8e5f00260a7412845ed870239cc37f830f0d920f24aac81e5094a0e0c1c0804f06de0e1417c86ff0436235c18780110dce04644fc85ed1572463c52149f993f2386470149f9826604a470049e987060e140cd86030379265e56a826b1c9906f606181bc89ff265c28284ff1881265e61885031855259606186431d1d22fe122902291671c843ded2cb29211d56a48933d0e822e32378c75525961c9a362c6c51e6604c47e146c5826a04dc782463187020dbc13782670f7a34a47f883c916725562061c4370185178e09a8d8304de578a2cdc975121e14144b3446f87620ebc8ae421b87020be41e486ff061e1b2446b80e681871b140cd821b02e641341c0838306de0e141a0846f0b3626c449089e9137e265c4f586e9097e1d0c2f1826d04de099c31880c301fa22fc4e6835910c2219c23981311f623edca118fa88c634134321830d20321ef40788a3a8bc74134321838306de3f84378812702620ec47ce94971e9d166e1a0838506de0e040b9821b0d8a11bc82686430b3627f431a90a88b370d041c2836f070205cc10d86c508de066c826859b094a04041868ae504de401a2cdc341070a0dbc1c0817304361b14237904d0c86166c3188a810bd2178c31a89b50f9a43ea318c6eb1166454a2cdc6eb06820e141b7838102e6086c362846f033641344b28ae504da09bc31a8631138e27e482b85e90b360b9c393833912b12b968268643215125961c183851372246431a878f0de20ecc4dd48b391b622bc4598993138e1d0c31a8758916742a4137859a88df066c62f897312ca25b44ba89670dd6)) (q (ReplayFast.packedGroup 6 0x14b6a4382cb117e298a1f9cab3151e2ad437694908307062443088dd0532186c3e6878d03364dd40308383188a060c5598a8f147e1bb4a4441898532186c1a387cd0f1a066c9ba806107060e140c48ab3151e2ad451f86ed0e8652441aa88ef14c2237454f8c452911062614c861b068e1f041e683d703360e041c1836f07820d0406881830e322a7caac81f704a22eac080856f0ad20e741658f271f6e408c837824503124cfc533439d948a19f451741838532186c3e0878d03364dd40308383070a0e745208a3d146e291452186ed03050e7614c87c10f1a066c9ba806107060e141ce8c6715221804549439d87e62a0c46c88db11ea22bca488ab1157a19241d2839c87e72abc55c818315750a6630d8347079a0f5c3c6838106de17b431882990de616e43a1949111de23a447888dd10ba23d441f835707e614b416586330bb60c342c48d3f2ab22ce426f452d8f821f343c680610a5a2bdc30a8ca48a5b2a7c3e683cd0f1a066c030834105f20ce4a4487250bbe176425284a915e6280402f8101168e12dc0fa94e687e70d1c2dc82990e861e3431886f3292223a442e835506ae23bc46e85ed0f821f3403086430cfe0ce4a4487250bea177c25284a917ae2f845708beb07e614b49ca4355848a0e841aa467f97de329433ec2452b39190e3c682990c621bcc2dc949111e220fc2f6834707ae0e041b782cb0c66176c186858904aa137a2edc34707ae066c009834122f604040dd856f0af2472c13945b98c620a642f683470f821f341e683d70f1a066c030836f0682176c54f8bab020215bc2bc85b905960afc5e645db8de6176c60b8c130c8618cc2ff45db8de61d0499e88ef11e2237446786431816303c2ed8649059618cc3444643878e3024a4442998c6217b41a387c10f9a0f343c6819b00c20dbc1c283410532304460a8c190b770b2c2f883390c6a236447088b5108220bc4678643179e2a7c60681e90c9216ec10a868b009e10045008bfa8c8717c4165864d03ce0ea414d868904ca30f214cc6310bda0d1c3e087cd079a1e340cd8061070a190c42e88f51082197c6548ca70c6a0b2c470882f0cfa2fdc12281e707420a641a980770212042c0ba8afc8cfb01841c287c119521f3465385f1068e0b2c1eb801306822a7c65081e9187a06ec8bd80a30136162469f821a8cbf0e141d2874506ae4cfc9f4877b0212145c8ab8ae315f22a7c3248af48c8718c42f683470f9a0f341eb878d033601840098385068220a446c863519460b2c321917b01fa04040dd804f09d615bc62a8d3f0be655640f282108c8701841c28381079a0f5c1a3836f0682028c04d85891a7e556410d8b39117e2fd231ac38506821bb419c8a8329121c942ef84a519362eac08046318bda0d1c3e087cd079a0f5c3c6819b26ea01841b78385068218c46388c0318f231d416585f10672183c41488d9290e12940828589009e34fc10a81e52ab1183e3a2885d11ea0d5c99f93e90c1e2bb2318c5ed0f821f343c6819b26ea01841b7863118022ffc60286e9078e1d04a3846318bda0d1c3e087cd0f1a066c9ba80610e8618046378c770c661d5c474885d11ea0d5c99f93e90c1e2baa300c7430f9a1f043c6819b26ea004c1a083390dd2524447788e911ba23d454194890e4a31cc2fa85df094a0e943bd8c2d18d2040432387050c0117b630d87c10f9a1e340cd937500c20dbc1c285ed167e2d0c59e8b1d16820e9437484c70c92193459d8a9f161d186e1a383cd07ae004c1c0836f03a2186a317c065140117b61a383cd07ae066c030838106de0e141a085ed02020c3430dc58909be2ce4aac8d291a7e09a466d4615a67e4fa4307c1090a2e455a2f6c7c10f9a1e3425284eb0ad2183c2f681090216455c5618ac515822b1c37685ef1165183e58d8b2316422c7c2f786330de61c842ffd2cb0ead17b62f68b63166a2d7c5b286ed0bde1d0c99e92cb0e4117b699f874510c2219446e88f3267a2d845998b5d0dda17bc39043478f821f341eb878d03364dd4030801307020e0c1b7838506820d1ca328101094a13ac2b785790b7217b40e781090bfe2c0c5858aff0c1e2c322ffc1cf021217fc5d28ba917462e0ca4394a7267d17fe0e781090bfe2e1c5e18bc50c1f182c9be933e8bff073c08482c70c1e182c47785ff11ba521c5c4460f978e2ddc5cc85f5153e18a470a460b8de61d522ffc8ef11d2237442e9487267e2f222f6ca57149a29645248a55145a1bb43de8a828b73472c73c4347868e16260cd937529b9138e36a85ae868f026c05187c10f9a066c9ba806107020dbc1c28341068e540c4b98967043612a438d8968868f0c3404d80a3079a0f5c1c0838306de0d0427183470b1203c42cdc39b046d162604d80a31ade15761cd955889c7066c2758ea7225a3d7c4874347861a1f043e683cd07ae01841c0836f070a0d1c078950312862a7c3148dbc868f01845d586290bb243b2030c0610f960d1a030c0130c2a018430544df89be396473c825d1cd5137e26f826904be3fc226fcffb04c6408a229ce1f1ede098c7b241ad837a38e40948e2080c301840538383070a180c0d641bd9b0604d409782631ead06b6030809b07060dbc0d68453037a004c03080a7061a137c076838306de525c1c183850a2a1c24307838106de19042d79627020e478c3988493090e) (ReplayFast.packedGroup 6 0x31ac42f8a9f11f2460c5ef452d8e861d4c5dd88ef074a237463b83c716850fd6094812f1c6d0b0e16582c3167e2d0c58e8b0f0dd22a7c1fa8649167508565818ba9174a2e0c1e383390be21d0437483a511b2238446d88f5105e22bc3bd82150cda1d4a1f2c3cd2ab20e043e687c107ae04b40c1815b00ba14141a3819b26ea01841a080fd1402028c04d821b0e0a199431485d907ca2c0c5b58ba9058e193483c43e58a0a0f9416582c3161d0f967dd81351cf904b61eb801306820744a3280a30136166c1a083cd05f244440c1815b00ba14140cd93751382004ca3280f10136028c1a0862f079a0be4888818302b601741a387c10f1a066c9ba806106de1574282871b2b4e04b44e4839b17fa2fe460083e50966358a1cdc3a50c924cfc47d87b6825b04a40978cc480bb0d1c3e083cd07ae1e340cd937500260dbc1c2834105f204b46018c790a5a2d0488881d128ca31b4051809b0c920e6ca4c9559046e090c36a805d277514b61c2819b26ea1e340ad812d06de300c3e08c790c1e2364414806118ea0e045d38347079a0d0414c82cb067217c4082804f042a07940f495590e3231b2096c3470f821f341e6878d033601841c0836f070a0d040968b8b182a306429685bb164514b61c2836f025a018460a83cd07ae004c1a082f922220744a32862f181a028c04d8bfb073612fcaac82370e3603c4ad385db180d04b61a387c10f9a0f341eb878d03360184009870907020e141a0812d179632a4376852d2ab21c6c38c86d5190e32842548569061a16b42dc862f046e315cad380f10bb70f946b145b996ca573c16584eb1a7915a6030838519520e045e58013068245eca3280fd03762d9402782cb03d20832296c061070a32a41c08bcb00260d040f2852d28ca03f40808b65009e129416593c28a5b0ca41c2838117960dbc1a080a301361c141cd821b167232845b2866517ee192c1658245205104b61a3815b03061f043e683cd0f1a066c1d2874506aa2364296877b11f2217c99f8129025e04b42b48cc52ab216e40f785da8b731f340cd806106820ca42dc809b01461f043e6819b0682086c2edc6651c9116e607e81011e2613aca8b85d91e1d15a60ad8183025a13ec1e6819b175645da296c061070a1934324852d0c6a2fd454f8c9e8a5b0e141a089f305f22a7c8888b1686ab217447a865e868f056c0c187c10f9a1e340cd937500c20dbc1c28355068e236442e88f50a5a1414653865f182114b66398bff0e8a4cfc9f483570212145c8ab8ae886ab328c2828c6e868f056c0c187c10f9a0f343c6819b26ea0e041b7838506820be41a383550a5a2a7c2b48505167a31a431781ef185a55642ee871b0e4212cc62d45698f9a0d1c3c68c7116ba326c3178c51097e1774390452d8ad214145e18b5d17e2329c6089111048a14b464d456997462cf45ee8c7317fe44441228c690a5b193ca4c4355870a066c9ba87cd068e056c0c183cd0f1a0d0414c81012912177c1aa8505175631a21aac7cd079a1e340cd9375070a18d463843478dda1ba463842998672129427587250e521bb437485f51861056e3e087cd079a0f5c3c6819b26ea01841c0838306de0e141a082f903120a645598a55156a2adc374874302b623641a38a61048a52643278aad0e324444aac8a3f0e0a0ce408084a50e490d1e1c1878d07ae0f343e682f906820e141b7838100c2066c9ba87c103120a645598a55156e2ad43a1815b11b21ba45478013153e0d1c51f94650c5e07bc04d8a85117a288a1a3cc952911056e1d2870d05ee217447a83552b3a4cfc9f4877b14c2090c08485170c8e455c1598a2703ca07bc0ad8a3f0672214a14cc2f906820e141b78383070201840cd93750f1a0f343e687c103120d1c52b8a4d14b2296c3748743074a0a6446c88f50ef6460c3248a47153e294a14cca57150628b4888862f14960a645114347868e0be41a0838506de0e0c1c0806103364dd43c683cd0f9a1f040c4839d15722a4c55e8c6707e623642968a43222218bc14c8a2315110fce3a283a510ba23d41aa877b14ca192454f8ab0873b1d0c319875318ce1ba4548434785f20d041c2836f07060e04030819b26ea1e341e687cd0f82062447788e911e2237442e88cf068e08041ce852d0e860f1c1aa8a63153e31141f9452d8f9a0f343c6819b26ea01841c18385157218d454943f385960f1c3198aaf15761924344439d94ae0f1c52c434791d223d417c8341070a0dbc1c1838100c2066c9ba878d079a1f343e08189073a0d1c52d8a2d074a1edc888864914a50e765218abd22220e943a2877b0c922ac21a3c8e911ea217417c8341070a0dbc1c1838100c2066c9ba878d079a1f343e08189068e29141ce83a50f6e2a7c3248a3c868f23a447a82f906820e141b78383070201840cd93750f1a0f343e687c1031244443178347155e2aec1d286490f6d0d1e47788dd0dd20a645738720853317bcb044189949229c453a8a7714d629cc319874118ce1d4c47788dd078e28c4888862f14d229bc51141838f9a1e34030838306de0e141a3861b0532060c5388a7514e628c431985ff078d060e14c861b068e1f043e683cd07ae1e340cd937500c20e041c1836f070a0d040c4886110be219446e88f911e6060c38c8a9f2ab207dc1288bab020212942b783f30a5a29145219183145d))) (q (q (ReplayFast.packedGroup 6 0x6260c4806112ad06260098709048a162c0c485fd032e0c342d64197802617f40cd834122f603f408081d709d64dec32e92628313004c122858b03ba06240ad812d00ba066c030870907020e0c1b7838506820be40fa83e12ab20af41a3917b01fa04040dd8197039e047c048811d0dca08543a64197809e07942af945d230a065c2e685bf023a0844a4988291056217441e835504e618cc60a8bf50cfa32a2139c27307373c446988f6286ab19fc60743478026162c3848381070a0c34152c6410b5d07d61d982a5002609142c581dd031204b40cd937500c21c241b7838506820be40fa834709b60d5407e95e908d10d5626d858b0e120be404d8468868f0f241c0836f070a0d040808105061a574c128864115a90a9600982450b16062402e819b07020dbc1a08a0100be13ac080835507c20c8412a93ba848b062402e819b00261c241a082451402017c275810106aa0c341f08321096e0a6e2c6962f14fa16ba122c18902b604b402e819b26ea0184009836f070a0a9418681f5138a261c4f889fd13361bcc0f385050e860e841228fff10c6219442188f305361d64323864f0c5a27fc1d996270f090a961b7838103120d04009917b27ca075c0cd810101fa04b40ee805d00c20e0c17c820f07c20ec4af481f5130e266c8ce8119048a3dba107c3c901cd07d615f898683bb0d0402e819b064a0f8438b86d50e320624096806100261c241c0836f05da07744c389f1133627fc327824504aa34d20eec6930d32169a0c4c061070a27f40fa805d03362a7c0ad806106de07740c487171a42339c09389ff13e20e6c4cd41f5868201740cd815500c227da0eec0610f22062438b89fe83130d0402e819b075e0f8400995590aa207d425b834122f603f408084eb2251056e0ad838300c2249a0adc06107060d040cd805d02b6055454f8c45075e0f84096937506de0e141a38189148628c451b8a3f0f460e7447788dd0e421294254810114721c6c0ee4189870a0e0c030819b26ea0d1c1a0805d02b6055454f8c45025a0dbc0c48a75156a083c53f8abd29120fcc46c420f83360ebc1f0852b042a45e428b84c883130ce41c2838300c2066c9ba8347068201741d783e1057a055454f838106de0be40c4871716aa14ac10a9179054a079414e85170f0a1cfc10787a3151e2a5c9d68a26841f0ce415e948911c2236c41788af041e1d4c132826f1ce1062619c834714fe52240c488e111b620bc457839d156e2ab41d281e907ee083a0adc383122204b402e819b26ea01841c1836f070a056a1aac19b09d601749ba838107060e145ad82ec868f319c3748a9283070404882810482b7066c486891b1252458c49389151ffe218446e83c70532249410d8918825b0e041c1812d121d05561d782e307c104b61c0838512ea01841c0897307020dbc4b0815b025a0e044a1874305ee1c34379850500ba066c9ba838107060e1419c818307460d5c430886511ba23cca4887590f1e18b414c815516aa14ac0f2885501762eb410d8b9082ab066c009838106822f145cd84eb02020c340aa4299867212fc2fa872683071bcc282805d03364dd41c0838505320d1c0c18976868f2194479949105871e3c4bb429980ba0e041a08215125d086e22e84eb16b1060e3a186f303361e3c99e88ef11d2237447a948905324fa430a85f50a2e2b6c567845d0b05056e02e819b26ea01841c0836f070a2c0c5d28b8306721d0c0c18ba90f1e056c27d821b267e04a40978e4a8437218442f88dd11f20a649f485170b01060e0cd937506de0e045c182f700c22e94386805d06822d54295821503ca2e7456883a306ae02ec3ed415b83364dd41b7838117061d0c0308ba50dd201741c183850682524447788e911ba217414c835702020414568809b032e52940b88a24825b01740cd937500c20e041b7834102b604b40c18b03174a2e0c1e386e90f461ef20c1c34106de0e04030819b26ea01740ad812d00261bcc0c183b316aa14ac1f081e5057a085410d87a305860f1c19c85f111c2236c417888b115e083ca4881bb170a45ec254809508e50b0e57f8595157d086e0c18b5503ca1bcc030801307020dbc1a08b0917122ebc17b87430e26118456e835710c2219441686c711e6161ca4887590cf618b410d917b01fa06ec027821084371c2418685ae842b0ecc0cd8531032e1e1c8ab836701f9060e379806107020dbc0c18b8917921e441d284c70c9a19242c741838f46182c47788e911ba217447a83c7161a2bfc3a0861506ae2afa0adc66703364dd4030838106de0e145858bc7174e2e2c19c85f10dda056c5e5879706aa2364391415b870a066c9ba8381174e01845e386ed0be20ce402e83410e2e0ecc5aa852b07c207945d882bd0952463c393804f11b203f450088b50146026c3828b9904362f044688b76825b199c0cd850516062e945c183c70f461d0c46c885d11ea0d5c56883b107c218545d4853122f20bb202ec19b26ea01841c0836f0f1a0f5c3e0818302b60d1c02e8505025a085438c82c316062ea45d28b8317420f1c1d2864928f62362161c50506de0b0c68b83f5026634348968cfa842b04b40c1815b00ba14141a387c1079a0f5c3c6819b26ea01841c0836f2ab207941f2804f042a18cc16183f50a5a2c7460083c7067217c48c9452d8a5a1ba463b839b267e) (ReplayFast.packedGroup 6 0x65e5a8895683132d4c4fb40e7802604b407381d703a201aa0b9c17314822a1c2f98ab282e705cc51a85ef147d05ce2fa85f11509056e79c8e8f02623f220abc157203e099c739415784c209b473140e7868204b418681010026075c0e88065079a0f5c025806107020e0c1b7838505f20054021805f007e48345aa8a25023e1c6c38c955301ce223c1518d791a82479c15c8188825b01941e683d700960184009870907020e0c1b7838506820be48bd8a1101364e8c0788157002e010c02f803f008a48345aa8a25023e1c6c36a95530f9e16b4355869f0d2a04b415c825102b5055e009834122f6026c051801b0b1a1c240ab85ac82b7137c3f1415780260d048bd809b0146006c2c6870907020e1415286130c22574a096c71b03e205cc09685e302ae0a8c6bd415784de09b4692412d99b2335c1fe8cd280cb055c1a0812d061a0404032804b00c2004c1c0838306de0e1417c8197064a0ec41d983af07924f940ad80150232073c27d851524e252540d683550fc506b60e784fb0a6624d43f18ebd1cda098473d415b83ae056c035419786820e0c0968157061a040400981d700ca012c1b7838505f2039c08f95e902b7139c28a81e281cf04040e7851509ce01ac0738043037a07720abc341025a0c34080801303ae0194025806107020e0c1b7838505f2055ca4a84e702b601acaf48a250086011408c8b550a660a8c0cb83c91a22039a0cbc3e1075e4f940c490611ef6418c73d8f291db640947dc875b14be0094123923a83132444644890e8307060c55c87a91565060e3d582da82af0d04096830d0202004c0eb8065009601841c182f902ae0ebc54f8155188a060c21090bb124e247c3d58924830713c438d80e682af0d04096830d020212940dd8065009e012c030838107060e140ab415b822e11bc1f04157922224344949163124e247c48782bf03ce1e94106412d80261c240ab85ad06de0e040098341025a05540ab8255070645ec078809b01462844032804b00c20e1436a86e10db6162c2c6912d294a056c1d983c90036017c02293c90a66060c447835b07de3aea0c1c515030606220adc2f92ab248340ff4157825a004c03286112ba60be41a0836f0706004c8bd809b025a0e141c080610096019450880f10c220554128815b07c244b41d88399237214540ab8183121d055e2e6838507020dbc0ab8383070a14540d684de831314540f884871555060e30184de82b70f2408b8183144a047c38b93c4825b0dbc1a0838507060e04009870900c2012c032917b1422028c04d812d054a0f2436a81b4825b14541f0832107620ecc1d79497025a056c02f804522aa176472787ad0c0643e20adc32103c904b6190812d00be0a6c00d412d8c52162c152406580261c241c0838506820744a328065031204b4078805d04660f8415283b107060e140258a110a2a2d5422f80610dc21274299853880bb1904083404b80260e0c1c2819b26ea0174025946502b603c40cb41e5875e006c12a962e832f144c2c2843d0b010626190821d07c1056e0ad801300960d040e8805d0336516c0c4821f020d06261a0804b002607440cd805d28b60f240ad870909c655620adc3850702066c1a0801300ba012c0e88641025b0b9c30983e1064208e2025c05d03364dd41c1836f070a08540f2821b225a09141a0838507060e040cd937500ba08540aa81e5032e0c3404d836f04aa004c0fa818902b604b438482f9009646e410785ad0d422d6426d8468841f066c1f083210b161674107900b04223a340938faa842308441348452841f17d49d4404b83ca028c10a8013032e066c9ba824506820e141c1805d02aa0c3404d809503ea06240ad80610e120dbc17c83c90306083c1a386a30d5255641d284a509b6162c2c681ed03fe012c06189b9137626cc4d589ad0dd2177c282851e848b0d040cd805d042a079418680130e120c9436a834707c106f60de8127025633da0deccf5026234220cbc15b03360e0c1b783410b1206f407e810109d6065a0dec3410336017410a8155061a16240ad812d00261c241b7912d048a06f210ac19b042907d60cd81f5042b08540ad858903c50d561aa826707350d561aa812702563c0a1aacf5702623bda10ac0130e120e041c28341061a0854500805f0c8216bc2c684b6842b0c3403080130e120e041c286412b02041a0fac19b26ea0e0c1c28513042a0f240cd834103ea28040f2838107060174186809b0312056c096801306de0d5408f8b39073a0e940dec493037a464471981291c36099471743a58d461a4ca748784873b0e041b78b3906520f2418681550e120be41a3858b0b1a07fc025839d0d461aa41d0c0c312910e761c28493037a397c4ac878f12b50d561e4830d00261c24aac86d5068f49742d7421583360d040f2838526ea01740aa830d0312056c09680130e120dbc1f091b9225a537410a827394fa09168f185ae842b0f8419084df037a46441088b250252392c71b878f1eb107d61c2838303364dd402e81e501e244540f280f101460e0c1c2819b26ea017404d818902b60dbc0358043007e2d54512949703e9084670d8e1d190a09741e48e1e83eb251c4968959129625244ad810b097e1e3c7cb41e58682066c0ad937507060dbc1c280fd020213ac289819683bb321466281251979065e0e795e9023d)) (q (ReplayFast.packedGroup 6 0x46435783130da21cdc18d86df0d3a1e1417e831f05f60be49d081b504a20b8417182a1035a0e3c67481751a5a344c685850b02a256d44a041b582f60b7c35486af0096096c0e59407035a0b8417381b48397331c1338d22836b0b7c9d0804b04b61aa4358811905f60be41c7850b02960b7c34e86df0d5e0c4c36886b10e6e0c6c3c2831f01fa06d46578d371a2a33e40dec0d32b6a24220dac31f062603f418d82df0d3a012c1338ce51956330c65d80d3088232e40ba8cbf052628120bdc2df0d521abc025825b05f60be40bd81ad05ce0e420d6c6e30da20be42d381da82f7012c12d82fd05f60be466382670722348c171825082330f5436f86d105f60be41c8838f02921dd2085c79b02f5024e940911724bd012e9e9809300961aa49b780fa820b007cab040e78ef21524578404b85be1104025409ba6da355a025cd39063a0c6c04d82b905be1b7c3688313063e06d402585cd19da06f49b780e71b021a943c28737035a361a073d36f01360b7c07381b50096041421d8ced037a0c7418d82b91a86173436883130b6a2c4c5b8820702161a9431c873717ce17ac5f6410b8b9a028c6954105836a012c2e680e7063a0c6c04d82b905be1b7c3688313020a072c6778cad0d4a56bc10587850e6e33cc08c8b1902162c5422e87991621072e02580e7063a0c6c04d82b90396082cad781191289072e08281b50096173418e831b01360ae416f86df0da20c4c65a8cb305221a943c28737196e06b6085845d1302261c3cc898a820b012c04d8667035a4e9c1058033014e04120dec2911abd06d616f809b063a1b8c21d85ca80970b7c6ab86a1009506b621c8cb883271b44189818389da1ce2096c5b51a8504666758d388217042c08c8b6917b218e42e88bd28233174c2ee8b750c722fa2085cbd516e22fb431c85e917cd039e04d8d5f05be10ec3338d39040233b40738d42820b10e467240e78076029e1489438814700b4a98409b80961a4416f409396da3352025d36f009501864ab89530ba22542025cc4919c5004e826809300960184009838107060dbc1c283410176041407e80a701360c3407383d70792060c301810b225a028c0f68e2926723ae2085c7171a3635dc6b3855b13be27843c789e281470d041c2836f07060e04030804b209a02ec04980fd0146026c07383d7014e180c085830d002644b409681191ee6577208cc3c907060dbc1c282f90232440ca3b410b921e042c7f1912d024e3e7a0c1c15f020e1abcafd415f8d521902073c3810706024c1a080bb01fa0c340538095020a1294826804b00c2004c1b783850c06039c09684df12ce25d44b0897302161bb4a4888ef10ce11c2096c70907020dbc59c9559075e09ca073c71b0e2e34fc66d8d2904d21f8a05dc3d90796064c1ea904d0126012c030838107060dbc1c2834101764fec081830d292e2a9430184df16723f6a05dc193209a012c0308013094a03b405d84d709ba51941ec838306de0e1408c80e726720e141c0836f07060f541ec94650232039c0858603025a0474714412d8c0606f4136825f025a27f44dc899d12b2271c49f85f507460d4c19c86ed294e1c9a096c12d25221e94374874306b2253c4de89af294e0a62096c99b138a1d0c1ac86f326fa1d62085c97509fe25ca073c60302bd02ee00980ed28ca0d048bd84a507b2064c1ea8181209a012c030838107060dbc1c2810b0c06188c08c80bb20c23d4475c825f1f3e4ee482540bb817627844fe89d5133a24fc95f80e6817704b44ef894f132a24dc4e5870d06721e3c95f82f707461d0c05d89e3236e2d54a378860825b1e944cd89d3233a039c49e4119825a4634494410b80260d04076917b0376519425283d903260604826804b00c20e041c1836f070a139c08c810b1252249c48a890d123a242c48786e90e1a0ce417b85f501760e8c3938aa911b224444298a9f03d2248a085c10b132a266c4ce92910a06057e7a8811d1f3d042e0858937125a24f449f85f524820ce428186e90e861bc2085c10b074606b40af89df13c2060c4a741ad929a274c4ea81838bea1d0c085835710c223740c189df13c2253c19c86e90e4d060e1d1815f129a274c4ea83390f4a1ca208cc991135a26bc49882d71231039e1d1815e8127012c1c183850a22039c07480f7090a0be41a0836f0706039c0c983cb01d203dc009917b0396075c030804b07aa0f640499465070a04640d6906120aa180c69f8e791e4e483403581cf036a060c30890710e3e249a0e7c12b037b04747bc41b595162a542548aa082330be41a0836f0706039c0c983cb01d203dc009917b0396075c030804b07aa0f640499465070a13f459b906d21e204644ab87a312b1024e38d920d012506b6073838101ee0f64025806107060e140d681198026018402580e707b203a407b8381068245ec0e581d728ca0f2c0c9838306de0e145528603023206d4753825f04da411c9f790ee836b06d448f8a291235046617c806b2bd2010c906811916aa4f120dac05f036a24cc4e189c5037a264a0dac1b513be26544ee8937037b1844085811d1f3506d625384bb13a6024e00d811d012506b61658aa4825b180c0d640e787060e140258341025a0c3400980e700ca0dbc03081d10202139c28a878d0c06078c0d6c91b121a24a48b18927122a247ca4892cb1531) (q (ReplayFast.packedGroup 6 0xa9634f92b484731d9c3538d4883d710f40e8c43b21010736134825d1cc5036e1468291207102e623481d0816f107407b919b0af60f9403795ab08be012c0e681a5091a0b9c21d8325241a01a401680b901b61a8434b8371016e07467f98e6f118e397206dc0b90af6107422f80fb01ee1074037857b039a123422f81a505ce0f94025843b064a4834034802d04720c9c0cf86a5087a0fcc251838707121b3c3709258817303dc2bd841d07ca01bc0e6848d08be012c21d8325241a01a401681a505ce56ac8cd862d08de0dc4316843f016f15ec20e845f01ee01bc0e681a505ce0f94246804b064a4834034802d0512466c30483d9016e0fcc35a8497240102de07b806f034a0b9c0cf804b2b560f940c084a5009e0f641b9838307120fcc35a87890e9a1734309861d2402164487f80b7092a1b9437381d112de0a9406d8b7d16ce2dec5c08a0703d60cec05c42a587560e9c5bc40db92060bd419980db1016203442988e303d61c9c5ba41d195922b3456b8adf15b2280c56583a9054a0bdc0f58333117107362bd841d08be03dc037844107ea0c4c27b83f30c3a1f24ac681a7087a11840e68239064204ec0bf41cd87ea11c420e80f700de15ec189845f09ee18741f9958d08c210f43e481a708761a6c30487c309e61bf48df804b2b560f94220952d07de05943a681cd0b221b9423b847902460fda0e6c41d0af603dc22f804b00de0fd418984f70c3a0fccac6846107ca54b41f787c90f8607440e6839088c30c9c230936488e315ec20e845f01ee01bc1fa83f30d4a03ea1fac0cb07ea1b3c9ed446f84b6094c234cff3132d1186016823887ef0fdc21a8f8287ef0fdc21a907e87ef10d485290571e6642ac772808523650fd607b857b07ee107422f83f50f92069c35281490995114e21c80fa87eb10742bd80cb01ee0fd21fbc0cb0af6107422f80f700de46ec1fad54b09f10c962bd845f06420c6c192832307a20fcc9ed86cf08c646ec27c43f389e646f427b43ef875a0edc9f943e58e3655220f7c4792bad073e0f781ce87af0a1c32243cd840e0dd21e5c28f24290f1e14395d4876315dc35687d8874b15dca3643a3a4e618f21cec41f07371a8422f43998e3e13321c7c7732b450e16288850f08ee1d8a1c0c27f28b90dd6134828d0fb90d6e1a98433026204ac7ad8f7f27ea30d21acd24b23ed0d5e38f854109a50d56134821e86a704ac09b8f8286930f643b49266866b1b7436584890a250cbe3b4869f0c890c4e1a5834d09ed0c163b4827f27350bf61f185b5283e326217dc287219d0b6e19a8304855706cc1558252842b097410a42d7840a008c10742bf86420c5411f42a98a925762152c1eb0c9e1c42040d54f02c6005404042a382764d5214dc23305510a66357959a84e70504a60930102f9099e022841900d9094613c9286841b09ac102820c848f12f49df409d84da02747e440cf819a033a122c36523d9027604e81548217022c085415588663efa085c02f02960c3423d80b2813b096c085809d04d23e948b285a3277210f47e28f5b1f8e10ec7de8441087e3b340bb8fcb221a05742da89388217097c7d6409d84be096caea809d086e3ec204ec25b04d2575404e84371f51027612d82692baa0af48b281af279e4fbca018ef5029a09140ed81e103de00b40aa837524ea19848cc810b047e0cbc4908917124e244c49586f70f36213446d809c821717343309199122624ac48b810b124d05560f78645072e0d140aa869f047d091612d94ed27dd087e339820b287d087614887790cad086e2da8215851e4f62108c69f2509083e01993710ff244e2106c66d287d07d60228417225107c63498fb283db102422a41e7921a2494166891683cb00bc60f41dd86921cda0ebc3bb2489073e1dd952483971bf41a784e90e71060e1a78182819b03349c940bd817a004a0ded1970c8106d61199584835b1dcc28841938b9a191c3c6866f0ef2465c6298c9d0bba178465291b516bd04b62a081ac814733346248d39199a33c40da409b837a191c69c811700960c7418d86d905be026ca6b9407044a028c13a841f23fa0aec0c9409b999a34e416f811719da06f4323804b063a0c6c36c8d270136356ca058d2f057604b420f8233087647f40c9c45f00de0bc43e58192825b4a0441a8875104e098c14980271aae10ec6a185b5284e2ed4a16409b85be06f4323804b0dc61b4431685af0396026c6ab91d70cd210ec0968c9283971b8c36885af1a7206f4323804b06260c7c20f82332b02072c22f806f032615e42bf91a88397012c371831d083e08cca1594b0837b0b7c21f8d5e814734e4a4e8225014506d621b8d52835b101490c417ba86a062a0bac12702a2242a08cc3df2c2103f62488a1c80c31de4505404b8096096c66694f500c2097c69740619a72012c12d82fd05f60b7c35480fd00c2338c13282571991018602582df0d5e1aa407e81190da21b8c0dd85a906261ac439b831b0dbe1a743c291d704b60bf417d826f1a3e361412882e105c6214422e95b500c227d42ea89ec8233337c1378d7e81fb0b7c35783130da21ac439b831b0dbe1a743c286a90096096c18e831f05f60be40ba8d851a56501c0d68cb305ce04641c8838f1a3a1dd4285814b01fa06f4683417585be1ac435486df0da205ec3ba804b04b60b7c35486b102f6) (ReplayFast.packedGroup 6 0x15dc15293250c2e1f6211ac085055901561c484330c9a0f8c23b8e51240e3a44746867900aa3a1c1fe84311d1e08d41818d9308963a2c248853f08aa1994442887d1d26232442b921503220a2c0a7915c860700d40eb8a0c846b37e432e82218fd23a2a02ace9119a233342188e8f00aa364c29c8303046a08848e881490e1d14e622883e30c9101562b88679080200d402a82050a720b5c3f58df91096112c74585451d261cc43b3869f04221f6412d92828ccb15dc3b389cb0cc3527c28642af855e05ae0b5915c8c9b10cc326865f889a37e2326c4331d1a10cc326864b07c611dc7438e7308623a3c2ea865d87fa00ec0eb94eb0d0e3884749813d251d1936219864b07c611dc6668e7308623a3c2ce868d1d261a1c326864f8a8a1752326c57113b90e8e2b8877302920e8a325c433240d16f62de92ac8c931fa42274643a572151c7a646358a6a4052319c54508a918c602182b88c5f014c79d460f8476183a30ac5470c2a1d2a311c7e91bb518768a381512405186e2da859a8c2b20549fc461180524c9a307c42712910ab601d82ac8c17581cab1460982c245ca301c6750cf24182300c28729b517b61129520862706bc1999515062647d22ecc287065d155e0d4952a89e71a7c94d4477a5c611dc279844d0aad169e74590d51bf1155e1fe85d91bf113ce971920708ee10c42268e8d1d1e4f4c6fc84491d0e1a342ce8e931d1654f4400884b1f665174739825b04fe533c1468e6288ef10c490392e309e611dc7478e911d1a155c01d83fd1fbe589473944779d1e481c74884f325c64f4c7288e8d0b4e39cc743860108ee17b42ad8e928c0301dc228844e8bdb1a8c2af84771d2617ae33a89dc8b4f01dc228913b0ff61ffc89f8821289a3a1c73187730bf217b42278e211d26157c28881510ab60f0c091818c89e7481c9718e510bde13cc74784511d22169c73980531bf1169e1fe86792a3a21f442b8e8b0bd655cc30044f38bde39447478df9240e3a44971845100a639cc27984011d0e3a347458d930a8e169c304847f0c0609fc10846038c06382a304c5a71d16151c2ff88cd1c163a2c301ce930ef2282c30045ff8ee6052c28945a78cf2398c0e6944d051e085441985b3108a533c1688e9304021a7c2d344f3a40e114474880531ce64b8c2ff8e911d0e3a3427985471d1513ce33c845510fe2204408913f0e7a513429c84f308fe382c7458e630e9618062fc8e2089e73a2c6c98421185a30ac34f8e930ef20f0c61984f3183517fe22880531ce63a1c33c846b240e4b8c745854708aa2214443889f1046233474987b30e9e144c091951902a652ec71045eb8cf23a2c73185470bd517e60a184868beb09fcaea45ef889637e2132c1ab04ca52fa2cec68d0ece15bc551926923ce16743bf847d119917b623b844e8bd7513441d84548a2b232c90a405580aa19e499044778abe1d9c23a869f0e622a8c3e784770a2a49a22f1c27706c650322efc03b2469176e35195fe8bb34c342eac4491d150c26a97832d01de0c222e8c7690d3e19022e5c2790c8116ee14095cc8b3700ec2cd45b9850a1d84320412f825e3d6a2d6c35d055e09522d4c03b2875169e21083c48b370a4c8894013802648aa0e3c225022e0a0c351948d0b464ca417681c7225512f601f81af04fa2d24a8981e4856308cc98842ad897a49b20ebc3fd0a7e409c93f40cf969206bca8982ad0562075c0674595877646c415c45918d3e49a2118c2312b7d163e28d93528b1b00d488f887100f61beca5e40df80a63ef2009c0df0025162e79d8f1b25023b1a2c4c6812aa9161e3ca879b13f9161628b815924a115a6336961a8abb4c8c05045518ee655da0fec1f703fa006a2a5c5d9221a179a29cc401226914ce20693f883ff010c0ff4531887241721c5c37b0716095a296c25322ca4a22295c3d90fb1147e85584371d2114563c091a08a17402c80d85b5202114162828291051e3b52282ced90526408211fc319064e08fa281c2b5076a4fba27fc15910b50e960a483a481770a14a3040658176019227ec407285d13ce1d9854a83bb1be40ee44f187661ee202fc05f2b2113b613f876e89d7573c8fe44e98ce217e2273d5572399138ea4e88ea89bf555c90b415782ae417481b825f1d1d137621b900689b710cc82944d782aa38e2266c27f0569132e21b8e728993414c1c4c4331ce50ade1df82b681b70e2426480db0526407a264ced3051e3b5a263ce73097710dc82b44afa0a240ac12f8e8289534ebc6e98dd707fa3752253c4372061127621b8fc2892f4c347604495a35a451a1b2c01f238d0be6945881326b906e600d82f9018e4b6437283650371124e022804123dd12365c98b91095e2e5a243c36304fe4d5a239c02f061a0a1c0a288e488e30894037409185fe0244a00446f9d1210bc74244698b463a32230c43721490fde21b90aa87bb10dc6ec435387ba0d4c8d38f3287eb10ec74143ef886e429a1d4c4371c1507763e381dc874f4cdc6ea840f21150e2682f80db1dd90e1e2198e92870710cc84b43738b5a0a0c2d34259823e006412c42a1854202021b8d3c7080a4a9c43d41cf8696073a19dc0a31a310cce0d7827b289d098671a82611c6d0c96114802d00de574c1a081d886270104a9a42f7a3460d6c71c81251c410bd622e86110845015e01a80d700ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841ca449f861a051486143cb81e24ef4a8790ea875b053c0a894c11f1100f6219803c85f7510c1ad41d7828a0bec18680e92a850246224849e80ab03a4a87403d886201541e591f31d1e075c2289379075a024401d9207007a16d4338916f0b3621d427488810b110f2e90380551d1e138c0eb8e8d075a0244a2a8e72875b0eb474840cb9b124f1c70940919bf210c42f78e8f1d16024402a84e3240d02461d68e9108a200f40c080531ce619e42a38cd1240e4f4c02a81d71d1a115406588851b262324016803f2a16398c1e581af27de09f4705801b24fa1854710836b0121138e2d183c687af1dcc1eb44d3821653bc1b39528875b2ef49038055075a0ffe23483c6875b481c02a83ad0d020ffc14195951d250ffe32e83ad807a0ffc32f803b0b510e5e3b9814b050e0c341ca8397075a0db224fc1412982113405fd30102fa02fca8743cb99a212f4731403d886200f2109c2252b0500f61e58213007a4b8c02a84d3240e127c7478213007a4b8c02a869305065654a5a8e931d1a1124745858d10fa169a24fc05525c600f424f821289a7100424fce8f19a2138c6c942139ce610c474783cb007a015423b81d71d1a1a14109911f10fa115424f864f1d25127e903803d00aa0a1caca42138426015223bc5a307cf0a1c92d43cb8cbe00f2110c57129f255d423f87670eda0c2c39b84f4842749841e59124819f00b413e80ce807b2ef401e8e9083e309f431f403da5c600f40f8920700aa52d402a85a31bf200ec7398679227216444008213044107c601e92e308a2481c0f89379006a100402a85b50ce237e4889859b07970a2c19ccb491cc507c674681f100aa11441f183ff0b6a0ce414184231b2600b495289b283e301541e5828303e211a46ce910901ee56920f8c3cb07ce19c42da83ff00aa0a0c1f1857127a6364c0f88cd1005a03dc11294270b3608e495294ad11fa21e42748017079e232432893492b690f9e2da805505060f8c2b88d93005a4a94a5689db0d4e151474943cb9d1a0ce673983ff28aa37e20ebc3ff1d1900f6748920700aa075ca5a803d08963a2c02a85a30b2210047398e930cf215149e58885042723247398e930bea0f2c73141d7807a11449bc9207141a032e7488035080201542da86711aba444c3bc828b1d262d2411c8e6309fa39ca01ec0770c5a0f8c02a80cb08d2481c6c9844b022e00fc746822d291a55bc210924907f603449ca859103e23a4430181d7007a39ca0ebc4550a7e3a1a01ec0550376221443e8881119221c444a84770922075c29f84cf09a625344e683e7007a1bd419c85b70b3222a410944779d620f2c73441138d3e4f8a065c62d27a60f8c971805508a217341ff920709f6032c6c9844b022e044c75f8cdd295a16d435d89b30f1a15dc3b389db13e611dc4fa8423007e53c401684a501ee1474033893904324742065d20707fe17341f180551b26045c0898539019616d474840cb8a2e13ec31692e308a227bc4d986bb0f1a15dc3b389db13e614fc23b89f50a3214744e7893901964b9c24f92d488ef49943df87bb1332268419b89f0822700b414392a480ab10cc72880550866175423b40558aaa0154089898d07fe1cf444084310866169c74780bb1d2518ce34093d48b4f1a043194555886210cc747847708661754089804f00aa173411d8477131a1cf4440820908660ffc22883e3084e39cc3428533165e15143478e9288ef01540898eff05b1044e2178112854709fc9fb41f1941a37e2089c4331b264e34219847702263a240f8805505461a04252807708660f8c74984490b4e3a2c971853f09221992151c1f1007610cc0eb85d483e310cc02a81f10ce23a420f8c2a303e10a962aa91e8854710cc02a83ff1d2216d4a13859b10ea0a9427441f18866015432e803b0866075c2ea843300aa39ccb0c8e90822710cc744938d022607c43338fb283e301543428388822711dc9c68113054610cc0f88e888547015401d843307fe0a8c97185a98c861752151c4331ce610cc2ea8055040e10cc1518e63039a16a2151c055007610cc1ff83051d26151422a887d223e4514936814f05463882089c05508ee4e3421983ff1d2216d4a1394550b3621cc43c887b10ea39cc40888c91006220432991450516053c08992e30b123a24274ce6304a23a4a089ce891d0e398c38781a104f20954091813d1c160d440898e2088ef10cc23b864d09d119763428e728c9b10cc32f45eb9cc607343ee44e98866015427485398ce21a1474044e9a71a10cc7488df908963a2c02a84331ce6081c2da83ff0a72164c27488bb0fc221c442c8885251a194428c93f88a7310cc73980550b6a08542198e890bea398a23bc1171bf10fa62b7935080ab01549bb42a591024f5202ac433240e0f8c219847700aa1fa49c640558c9610cc74582a50a7201541f1843308ee4e342f584011d0e4d6c29f94eb07d2382caa38e208bd71a8c15e80a319a20e8a2c6c035223e16348a2926d2302053cab38e208b1f447c438858f22890a962199207271a10cc6fc864d07c610cc23b80550a723a2c15286a3006a17ac7498e870cea075a2f5c5710bd63a4a152d32f050a0a92326c44d1d2117ae2a285ea8a7310cc74684331b2601541f1843308ee10c4af78e8e87fb05241c24303850a4d82156d24302f90a9635183df0ece) (ReplayFast.packedGroup 6 0x19fc34086770ef2197c7428ee10c2a400c327902d0d070e0490246818cbe195632a90528cff197c33ec091212919ee15a89848cc70a4401991008cbf197c2198e8a8cbf11bc04882d90cbe198c2198df90ccb0a442a2867508661de490a88c1118a44fc452944d2bb214947318e21029e510a331c6550711197e30a8c4a8cbb05242b881ac8cab3ecc237464f85264a04326c8cb0ca918ee932947904a918ce0ae95d928a201fa2a8d3bf09ef5144aec44a38f3e154425187af0f423292251c5510f3e30943cc8c22846b13e411a84f682771dcc251411d8276047230ac4a30ee611be902846e8c1709f432045f18b6a2faa2f7cb490bcb140cae0459d8f121e0c18a86cb0e6d0b1e2ce82c713ee1e644fd459d93c6277c3cb89dc89a74e84269454b8b9a152a25ecf610979086e12e821a819b00440664401a296167211fc401047d0d2634f83488bbf00fc9244057880a015a2ebc5792c6517562cf953883731c240dc42c18c8e0b0217ec64705f9064e28b8192843719cc10d43b187be0ec202bc02100ad087633b821c8b7b4ebc6e9417fa48605fa2dbc9b5136e175c4d945a9a5c63f3a192c02d00d60c9490644f781ee13da032c02d064e0c5c10c940500ca48aa161c973058625d2233c43720fd1126224907a819b119c06644a3850e1902066c0cd09450e1e1c390968b3b234c8a881da89ab13547738fc502a23e1226ac0cf1d9a054c76542c989aa56d486887af13fd0b1e3d5879d13fd027e04f80112a350b161638a79147e0b1453042c78b3a0b241638a328b3b28bc1668a5c8b0f26a42c389a71349166e44d89b083c306bc13e81e08aa31e7c8ad8c8d0f36307229cc20100a1147640f881d1022447c8d5422184420cb21b4c04506d113fe2198df889d300ac8e74477aaf2185c3e84463851a056498b4449988e420a048c4450121102620486328123024483d80912721109e21b90dc87cf153c27f40dd805e0c340a280dd1bd50e56401807e86d713a46ce42efa93e144a15fc71f092230ea11ac4630915088601595de812300f4742803d01221a4c84941d3804e009478c41798b4a1b92048c0910729033e0ac91a481230f8c2f7859b019e11240bc809103a604f40b0928f0942138c01e822104be17e48164221807a0f8c211908b211e424484b849108061a0c38f8b91187230ec31d94a10a25074e22682ef0bde11240bc809109c6074a048c44d007a3b841f180910bde033c2248179005a03dc23b82210ae2405411a4221828e55443058220846b05e42f780cf0ae211242cd803d07ce08d415f804b02920f1c6a69270846b08d41b543e7a48e3dfc0958f2e86d741047b888831e3908d613e8b490cc651720bcc44d007a3b8404885ef0b36033c2268449046a0dac1f181d3027a0584250817883a700f48458f7f03a6423c1d1c03b0ba90e861ad807486d700f4847900321163b84248803b0bbe0b7c845908f1a9a1a3415f83a11e5e00ac07481472c0e4a3c84b854107463dfc96d92af06d61b948d085bc87473b848478b2b24da514429143a1874217e47bf43a196561fd211ac449089a033c2cd85ef007a0e848478ee121221474b0285f91e5e3dfc1ad82348743024406780f70bde15c4346842107ca0b7c1d142bf84b651720bcc03d07c6422c211908f2122100c93540cf812217bc2cd844d02f206ec1d0803d1f7e3b84224908f0076056495c87fb0ffe204441080cf1efe4adc79781310b9e546412d9595212d033e6a682df024e1d2c92380cf1e5d05e601e8fbf08920afc226803d1dc200ec0bc815925721ffc45294b721150e86226803d1f7e422c770803b0892423c2f8830582b2489c3ff42bf889a166c04885ef007a0b7c8018ee104d200ec15f859d21220c1428e42bf9f7e425c224908f0be2173c3ff8f2f10424adcabf8f7e83a7100c8484179807a423a048c59b007a375404881bb07c6081429c8035012205e413484370b6e00f40e982df1f7e11342ce8ee1212e11242f8908f0ffe173c4108f2f2afe11fc2a88f7e82f300f46ea817903a508fe202840721a5074e048803d0c2a16a48454179886e16dc01e864d012206ec1d040c3884e030a048c03d01223752061c57129f255d4076847f0ece4c6a048c3e7086e16dc01e83e30bca02447df80c32122109c797820b01a62524482823f27b9024680180911f7e030c84884271efe082c4a48449057e08fc0bc81d3211d17962f283c72005163e06684a087cf163c01e908b07ce42448fc85a98fce21c49e385a887cf400c2f283e68b1f10dc2db803d0ae2193401e83e30186424421391f90fce113477089af0b1e16a2326c68d05be35341d14615840a00d459691d28c1f168c143849f0032433a301d20125a517c67df92b9211d033e80180cf205917be21b85b68bcb168c80145df8bbe40b2243c13b090d1756ac3926c8b9f00940989121257116de01e908c8b531124847459b807a414a2ccc40326191636134825f1fdd147601e9003205a009c134851c8aab40b42ef9002874300f41d045398186183a274c4e9040e363a28ec20700764a7c14687fb0ffa209443a931d287217942e74189831217c454d43a189ea08ec1f18427074113d66ea95c720d608247fc44e9ab8e18321cac03d1d090bbe01e8ee0839b39cc0e68e50839f068c0d381cf05dd0d863b186e5065a)) (q (ReplayFast.packedGroup 6 0x466217843302310e7e959947f23bd04667448df91d2200cc01e8e83023238e41238e8d081a19c4321816a848f10c4b128e8e823300f47418df900663a442288bbd048e3a1c1cf8e8d081a04647288203047201ec749911f10fa169c0b541199d2219c4206803d1d0600cc8a187e70e7a447c440844300f6497c22a8e8b0516398c2a2827904aa3a4c93286a702310e7e351932f0721091e01e8e83073e3a341e68123027a051c7108e0b010a091c0b543cd80660f34a938e51040601ec947911f1d2621f420443cd8e7a2204204928f1d250e7e20584510d460e7c70580d7079a00849ff8e62879b1a8c221827902760eae1088e92873f11440a3928f07233a4c221813a871b035c61f4375a4ca0e42062d44326960a7c062433984ee57e2160d26529261da41c9428d8ed20a32062c0c502f90abe93b801926bd0a36353956884cf0a4c90a421b8a3a062a10cd5f12bf900561ea81632b6201249969501002a52e210ac27904a9080e1458293067107a61c6828125ba168c11395a0839b09fc2e8412b84fe0a8c1b18257003206cc15c83bb024102fe05f95d0821f3afc72d944d1cd903de3458eae81cb00b4a9680668073057404295d9102e043a01bc037007239ca02fd2cd203d00e626d80378072111c3248433007200fc01b80f72ad6111c22585df272a017c072908f20f640b4845844d04be124484a86bd0d721b2484b828718f503de21980370072111c01f802d295e086407286bb00be53c4225804b1a9a423c83d9091089a03dc84a842321160b0424c405f80720abc01b803f29e20394025812b007a1a7402f412b80720abc01b803f29e203940258d4d00bf184cab785df045a181c071805f23ea458201cc0370c2600e401e848b272100e6309846f006e03947428ee1025642541488039056a40b412f85290d3e425c0a482870fd2524c5bc8779211d05ae2218e8a82570394048938701f503de07b83d080735234294403788de03940b5821b0072073472884471996333c7428e630cce06046fc828d088a3a44a2682150c9a47c497f85eb106607a41d580370406211442982d3088621a47458665073d00e610d84470866086c0b580e50cce06042c6902d2006351c6a583cd1dc211141ba828d212a080410192810a52193c966912704ce44fc35a869f07563cbc46080370072425c09592152c19086e324843301ca05ac2aa844b0436199c84786d901221a7c84a90970ef21a322aac4331dc2155483d421b8c9210cc0b5907b21221b648169003043619f21e6cee1212240b41e6900282d71684223816a8d7b1a7c294416b82d619263048e848c3f1394466416b8866400c13485a1089a4254225908f0db211bc07286130d7a1a7c797909702d61de40a485f904fe0d6c52d45fdab52229a2d0c46f01ca187c2d086890c2617f47288df91d221b64221869f1d161994749461381ca11bc1d286ba8bfb10cc2d0c61f08de03948018e85212a09a429485fd0c9219742d045fd9dc20a4433386bb212215dc3b3820729a2029c98c8f7f00762cac221907a8b4310643b981490bea184c2d085fd04ce569c8af85128db314a4072461f81ca02442944499807e187c21184988d7b00fc01580e90c3d13de27b929284cf00ac07482668d771af404886ba87a347448ae953707a10396072938f084e04ea36bc27f25451b26226816a8d8f453c94d915122964b3a33dc71f0b2e325a330c0db0cf50966a21814f06c601f4145825881cb039422186608d0b2d2428194568cc3198401e8e83086619869c480e5084f1fa4237442189f611ba072c4271ce6109c072938f012210842378e931d223a2c743928f0aee1d9c33c853f0246051c09e8e0b1c42021434284471d0612443308c7c8d0b52a46fc4427886610821f2c6790d0a42e21d9c14f242108d6219842681cb0e1c3638417008a4e3c04886c901ca0ecc8ee823487671cc407b857d07ca1d9c3e783b30f161b7c900806e8d931b1c9c786d7074a481c36446d7a71e1b1c21986c98d92414a368c5ef25c91b26742857d01224254848867307b21da43ec87d50e5a1ddc93286c90d1a40b422382b50a0a0a1c12f8b728d9309fca7286448d8f1a24210d097074a11ba11ac57d01ee1cc421091ff046a1b2c38183b329f91b0e76c815d1eed1a660a086988d6b141497e46ad880e4d4a13dc30d007e00b40d7827b0666006ca02953a862700b4189469d888e35120d8c0890362134a156d4c1005e050498082ac8d334764980952f02f91a5e88f80a08d2b049445843b38fb20ecc3e74609807a3a0a2d8c2070b2e4f82295d3010c110daeae3836a82cb15dc0a483d902ca4e942d881a686bf097ca1941658aee1dac295411d82ca0d7c08e423f9bce37b411f90c68d271fe49044499807e01a2066c0190199122e20c9612882b48e4aa2848a81cb1054072849924451a3e2b79600893f03a424f46878646040a247c77913450fe624785b307f11a064fd94791309197e02996228cab053ca6084d4827704ec32f908e82771e3434087790cbe195433b846f07021a1c733828f0c9a04ec72a468781221a34816828704be1a1a346d003205a0a3c32646558cbe1952345ce69289a395a32fc65f088e1a2601e93908d0f06f45e2416b8f1251e40b546818122425433fc09105b1197e32f867f211d1936326944c8cff) (ReplayFast.packedGroup 6 0x10ec74196191ce5075614b81d51d1a07b4138843b1b2a103c74b42c1806a0d620f6c43b0aea191c214843d2b1a117c4d781ed136616d474b8e9b0a823a7a0f6d41f048217142cd41d59d1a07541128297087615d432381ed07f610f4ac6912928a60e5402185c905823a5c2da8b0713e10b06201871f1d3615044ef41ed9d0e0a5c0ea802d044a10ec2ba864703da10f41418e8302323a2c95285b51d2615044ed41ed852e075421d82251d063a3c33481ed1d261ac42dd41d59d1a0a5c21d81d505823a0a1cace9f08063ac20eac2970aea0f4414b8e870876041c15e8e831d1e30bc33481ed13ce07547494029801a372c6dd8def04d600346e58da51b7637bc148867300520e4605382d100121034423438d88020cc633792208623003481642c188063a1a152c00d1b663c247e8838d1f4d0a5e0068e8484e3101c2018d9683db37e4746942722d216d438f88791cc61f842fb8593284630ba0eac6b11ce50036219800c807b17bca90400d807a0034b118df882d706bc25b91de80f30f548b3400d886611449c680911d2210cc006400f8c4a13cc313400d801a01e4007848b0c11003e007843304e1003e0b581ed001e003482d83d30cf2110c20b81d5215d09c60b581ed001e19c413840db85162d2406d416b886605aa14ad3ef169206bc1bc85e503b107d6464826683db10cc9c6807905064954006938d001e18240228079040608940c0845502d6110c20b91711d164b042a3815901a201f440087ff119220840c5921503c608e4749416ba71a3a3422a800f0c1201e4101818103da21f488f807d02b205aa007c433001d07165a48fac801f00342288295038a4b8c217938d00f2003411284510122071c01681f5295e4e3403c800d044a0a0c0078469245e0fec01893d3040633447448e83079e15c4a1393f110f6053c1ca41c588a200340e28295806e38e20e2c1c5271a01e4141800d08a202440e384010c12011447e8e391d0e3a347498443054a1c7c745819903361de416089fe838b003403c938d044a55e208cc6a7264901e621981c50c9610cc08c80790cf239ca08cce5100f219d433883cd1d1a04647494079886601e40e2c451271a024474840798866071403c83cd04e300343048443082e09c20e2c43300f20f340068609038a106422182719ce6075474541c59d1a11140c08e7303da1574745407980f2114433f938c80f310cc03c41c38bf23df203cd38d079a394403c86a30c121144325839102334e34304844304a23a2c731815923e2096c108407989fe00349c684df1d26156c7468609008a332c66782bd0c5a110c20b8e8b02b21de41fc85890232228445388ab104a232444f8803242a194403c92b9052a0a5c2f085d30bba002400081c503861ed41988311107e4ac413843f9910a21f4464885707f113fe9c684df1d2606042288091088a160c2c28e8a89bf481c9c6860904a2398c22184df1d16096ca6a41eda1c207b474344dfa50e4e321e6c4330799073e1ef93252b26073a24cc7b10b0d11de9db819c879b0f3471c8451271a003401b95ef08ab11449c680911d2219c474643cd888a38e4228846f001a0f349c684512bde00da1e6d38d08a20244748800d08a200dc4c7800d271a114401b8e8b1ca2024422a8e63052606ac14283d502921dcc1c983cd06a23a4c28a824e88ab00349c68451006e3a1c745853f04f2094474981490bea1dcc19c95071c421c24aec85fd0a591116221860882170c34085814b06c110c62b792e087f319441fc8526881b20942d843d3807a420a140c225005a019c0808281044a045c18b831507a60ccca99440b864651aa0b3c56502cd0f960a8957087571d9c2bb850c84b3050c12c42d984020b520eac547001a02840ac829110021ffc46488a50ca60754291409f840e027a0c3c5ab252a498a006c431001a1a2204fc1ab04ba20c2006c00d2459005e105809e801b4e2c228800d057a111c00b8091056a036c16c86790cc2110c2198df91d1600cc03d9101085e200488f87770ef23a24425887d1d261d9c34f8e8d081a082c299897d05aa14d4216861f0fa5027e010820e803b1de43314017a7160eac2228451001a0af403b803301220f942198e911d1a44e4148840d0416087c40087fd05ae3f7c107825b10961cf47288535003a008400b82d500b206bc5a485e50036382c1e0818701a2027c0d38e3887570034222938b08a20244019827f088610cc7488e8b22720eac3ff840b114a3a1c2178e890bf2084432e8e211d260aa471c43ab88a202447488033227210bc74487fd0e7a4dcc7ef8e510a8a09f41d54445888e13fa026d2f500f5005e00b804d04ae4a8412941e184fa4fbc5a492e503c20aac1da8746881353046c543d182920a143b9950723aa2844aad43cd850a0b043b486a708ee1b021c4c091050a54ca185c6a30c2907960178b4903c20c2c0f242478d4604ea006c389001a48b20e0c4e71b5504662a393628187054496292f0801b10cc228800d01222ef2006c42f023210cc2288e891d22197c7488cd108a2091c74684311d1e112c74581c10ae2137c71084471d06030c01a91f71c1621cc0108085001a06a46418e6316fe184474982391ca1070674882471d1a19c42188e8f08963a2c2068e87088e3a0c6ae85b5025a1ddc0e08e9305161a9c2bb83df1431))) (q (q (ReplayFast.packedGroup 6 0xb562d186a107ad019621d8e8700ca0a44747866d087a3a2c05088010ffe232445292151d0655cc7498e21059b15cc7ae406580ca39ca087cdf9021e3a1a14ec291227609ae97a960e82d305640b4410f88760a74032c02d0c8e0894a6b8211021e1aa4141843d05e60bb49529287229a54fc14580650a960fec166826b1bf637f4a718dfe859b3a5c75494e31d61019614182250d520bb417983af057a026c670846900ca579415d426b8e6a09ac74d83311d3d09ae01d942710f6200c03f81591d8219bc38f82fc821f37e43238211021e3a1a108d4d7044a00b420f86af2762532402186f2821f535c0c8810f005a1ac4363843d29ae084474e8e9b1d3e150c38f94188423191ca6b843d0d6200b436382110de24c3475d4211857a026c112802d04ea0e7c8ef86d50db61e0cab2922506f60ed41b783250b0e0fec24b8e9e83233a0c2018e8c831b485497a807e821f02f4a6b810f1d1902f615e809b044a00b413a81af073e477c17982ed0daa0cf405e83af2455043e3788e8281df0a5c37380ef021d05a60a88e2a821f37e421d8e87087a043c3648d9301b2008c9da8e8a821f1aec37c8e5281ef0d6474640ef852e1b9c0778df908760b541358e730522107c3508647021e3a5c89287fb227e0e0407b410f887a043c33b8e930d4210f42b987670b221434288949f02463a2c0ac80a10a861ffc410818d03160f0416687d90c2e2d1425a8b28821f0a44350864702d2043c74d8e9f0786123a087c2910c8e44943fd87ff227e2294087815903223a4a087c381021d05a635081810ae61d9c108825b02d23a6c0ac854315de2f8c80a859482d3449450a87ff078222943ea87771d1605642a1816884d710ec73982d51ca23a3c741866d04d60a4401d8a1522020f041e187771d261dac36f42d59bf2165c7558e771cae19cc10380011d5a0b541c8c43b1d2d0b56148803b2276029c400825b10960b543b983c329863ac2000c2070ce609ac1c88001014d0a7614e8e828b2f0a741fa4391840e0a44339826b07210a7673996191d1903be6fc82970dce165c015829d083e10ec3578233276201bc02180ef29650a761fa8e87087a3a3414e8e8a8df721e43f0920a8df34c3472d4597852e1b9c0c086470b2e107c21d86af046601bc88386f389d60d3ca594597852e0fd414b8e870b2e1bcc35482792bca172c3b6852d051644943fe88751d1a1bde20194268b2f0a5c7438e8d020e394474784030b2e19a44d8845913cd1bce37986f58d523eca379ce8d0de3100c73191691d1d0a760ac9628844305648a0416b8d520e02072c1af04ea544c912829f053a0882043c045005a23549f78b4904fa021c1da85e502d60392376c4030dd7509c8d693028dd341fc6ec840505ad01c620f80708dcf3a24065c0cb1c711b8e21d84d68dbf1aacae146d99f6a3c141388db088133ef42028db083ab117c0218041284a13aa065c1d501960a5c204843b0d933a1c361cd93080a3a0a35ec2910526398235dcd8f080a394a204ce87087610f47458575273a191c0a4850f056e527c74995eb1d050f363b2947915a5015e02b93c6819737e40ea829701960f3420486bb1d0e10f4745843b1ce60ce474146bb9d0e051c21e843b2b2e527c2358e830d5e568c2ba8647087a3a2c248935d139621dc43d88971006134447682b713ad10266cb843b1b2a10f46cd935d10ee21ec44b88030d7636441489385029e057420446bb9b2e10ec6ca8647028e10f46cd84910aea1abcacb846b293e568c35d84d187be58543ae81a301a24ccc268871d0fad1aee2ba86471b3e1ae615b8c808673561c89d40cb879a0ce46fc843d1b2610ec74386b91c1a382406591ad24511ae6741935b1d15015e43d87ed00ad13c633b9214856f15d4ad182b709e2068a35ace7305ae394219cc575079a191c3578231887a0f540a491d50346563cadb8103062a471411883390575003600686c2847f003411f44f5801a13d20e9c00d03a5141600685048d3f0034a404693801a2caa346c00d21cd1a2e00690e48d1300346b5467f801a3a8a33ec00d1fad19e60068d008ceb003471e4671801a3892332c00d1d49197e0068f468cbb00346b64651801a35a2325c00d21c5192600690168c8700348644627801a4112312c00d21b9187e0068fd28c2b00348474613801a3b82304c00d1e5d181e006908a8bfb00346a645f7801a3c722f7c00d1e8917ae0068f488bbf00346d245dd801a383a2e9c00d1e9517460068d028b8b003478445bb801a3c922d8c00d212916ae00690da8b4f003487445a1801a41a22cdc00d1f21164e0068fd88b1b00347bf4589801a3bf22b7c00d1ee115960068f688abb00347c9455b801a3e3a2aac00d1eed151e006906a8a8b00346f6453f801a437a299c00d1fa914a60068dc48a4f003481d451d801a410a28ac00d1f5d13fe00690ca89e7003486244df801a3cfa25bc00d1bc91156006900e88a3003474a4445801a37c2219c00d1b6510be0068dca885300346dd4419801a3e9a206c00d1fdd0fe60068f1887a7003472a43cf801a3a821e6c297083e4e7421e81492b46191c8cb8e9328363a2a1cac66f243d075674481d51c710d66743840f1b2509c60198693245107b62a084f683ab3a3414b81d503da3a1c21d84031d0507b66fc843b03da39dca2a8e9683db) (ReplayFast.packedGroup 6 0x51c04f810700662edc26d820d04d208149e680a7251e19dc1c3409f813e003425284fb0196287c0a386a3251e1fa40dfc13b070d027e00684a509f6032c04f8155094a013c1cf8bb7143e1fa4504801f04122dbc0a786932982163204fc4a509f6032c0aa800d013e041e01b923c813f129427d80cb176e48f40a384a50c8e03a4b0a804b013e1fa463f844f1412011447b84a5028e03a4b0a804b0706191c38f813b0ef215044ef82e708ee27fa04fc6471412041c3598387279a19bc33d404b91a65284057400d8096003404f81bf1b463c5c79082d7080a08c621d8f2c837f027c00681bf01ae08c425a843d20b24d6c144c43b20a108c62758ff4837f129427d80cb013e00340258db12c3e36e42ba8dc90872377c1d3826922760db43fd409f801a012c5db8609247a035c25a84c8801b012c0068647013e06fc25284fb019636c47d280931f5a05ac2cb41bf8d5e12942ba823081c715d422f409f8096003425284fb01962edc50f86a3247a024c1c083108097003425284fb0196027c0ef804b1e0a107c2ba845f0d42114a025c4a509f6032c006809f03be012c7d285970d423ed421d8fbd22761fec05cd13f25020e047d6404b883e12942ba939d08be1a8415281492b46143c3b891c122be4cec24486e108ca16bc025835b1232247c2628926809715d420f81490a1e4e7425295a3238212c450880e308be1a84025811d2696480414480b9037e123426284ad175d0abe82c95eb20a10a9620f857508be1a8418741df806e055204fc00d094a191c04f805d8466017204fc00d094a13ec065838f2bde055202ec41f0d5e10ec037845f0de615d4883400d894a13ec065805d03be0034805809f1e56197c6d382d7080a10ec7a1409f813e035c25a8547087a41d49ad843b20c9027e6da85451b9e15d41488269087237dc3f490151bea0d6c0018dac801b077c02e84a509f6032c0068da3003e103c01485bb1e2a3bfc21d8f228053571c107400d80ba077c11d84a509f6032c012800d0052027c20780d70582005c8e482a50412123c2ba87e9202a3162152c43b1fed027e25284fb019601740ef800d0052027c6d8823b0c8e15d40a4901506b63724148820704d228b42668a2e813f36dc6d782910aea1fa480a8dbf06b64dac6d440298052103c00b85308053009417784391ba20a44339820704d2027c98c82d11b8e053c42382fb27310036012823b0c8e13d401482a5081e083c06b82c116de0d94828850508861684095800c854b10a42178269013e250c13f8528805313d411d86470d6e00a44aa840f041e19a482e41df80ba12941c481df054a0abc787838d0cbd0abe25284fb01960abc1d08f04855f009c2ef85c50066024c20782091dfe450c2fb8b6f09be1f9c0a78443223e17bc89e815d05160abc2c442a583be01741c484a509f6032c15283b707423f1a1dbc5330a8a024c28e87e90bf214fc88c859a854b077c02e8389094a13ec06582a5076e024c1e6843382d63eb21e6c57507a10ede6d883a1894a0e32152c1df00ba0e2425284fb0196191c1d0843301fe0a94049820901ae24042d4851522b2110c12887890c3e164c3bc89088743009c91e8093081e082406b8b6f06ca053c14587e90d260c442f1858c81df129425b842b1bce1bdc2da887310f244fc3f092810a52094413c84450cde1c7c2fd80ef249a2e5c10088d31601077e02e84a509f6032c0ef9368872710e46fb41df87120e3c25284fb0196165c013857502920f548ea81a301a2053c0ef916c871f129427d8a1f01950e262528389176e3e941c6c5750d5258b21c4c4a509f6032c187c43920190bbe21c8dc080bb129427d80cb00ba0c3c1778fc71f6a58643718fbc85df009c01b81670aea0bbc82d8269210644ec79b87fb26d20db63f8901507410bbe2ba84a50c8e05241b682910ce658641038269013e000498c90852056053c3b987e9251e09fc17783cd21010db60a48439071e4172187d00b071a3e940b3c43b006d03d61c6900a80bb129427d80cb057a0cec07a81670ee65334142933b061e0554354805d29fd0c3e14294cd0ee617e40a183d502c20474ad1950711ae1c2c1c48317061d059e25284fb01960af419d810702ce0cd625284fb0b2e032a0b3c143094a191c1ea816102ce0cd450485750876568c1d290830942465c85d95eb215d0cd61ea8143094a191c50f85750876568c99881a3074a1dc4a3e933b2436122437085c310a2116439a40f5894a13ec065861701ea0a143b9815f02a903d6142877307aa05243f4950707260cd41b6819d01ea45eca41436da38a0edc8bd85f506d900e630a83870072163230bc4a509f6032c9b486170876287a30bc59108724f348428f89087a100c17c90b08b2f10e47e4459588723f9a2c8c4391e7115ae21c864a8a9710fc04844eb84e2101425cc43b200112d60118033040a49ea24bc0d925e6201425c80c2892b110c30a448f81fe24021d3c43b1ba50e7e1d3910a871b3fd41bdd61920010d6624a86f68687056405092c32955077e20791c883071abc113802d29ae44bc20f93b12992117c021856b09d6077c397818280cb019474440ef88061bec37b40658dce0a5c03280ee867b06f41c642fd85061d9ca6140659bf210ec7438065087a3a0c364930d1d15043e1a1861723bd01966fc810f00ca)) (q (ReplayFast.packedGroup 6 0xe1c33b821d04ce16cc188800f04fa076a0ebc18100ee48f4213861502ce0034057913d0ffa21d49e38fed0bfa1294185839f055e18240a3928f070e15042a884e70b1902be145829301172d241884055830201dc252800d02ce191c1ce821305f203a41c9828700aa127c18680dd03ae11cc0a282ff01165014057859f0b4a08a424183610da60e5a1c9c27d27de2d240d792a3076a18c447b42f9894a059c0c080770dce00341ce83a3084e0e4c1098647087600b414392a505f20a4426382b512ba260c12f84af0b6a40d2263c287087600b4a7a812b27de2d240d792a324ca0ed42c781d9057205fc1c58329126a182c22e832485f3416c82b90511e42100c2ba82f9202a3dd21d1d39d083e1a842d1822d23c218ac898863c84271aa4109439d830201dc252800d02ce109c32386ef006e0a0c112830b023210041c3877307aa0524a4985868727059c2138615214a10ec2ba908107264164b0c839d215d0e4e2ba86a900f2576a0b3c4c71d1e059c21390b1271e511c07d8ddf01c610ec1fd908526ba4d6c1d1887b1e723e244018392898f10d4263416782ce505c21a8167a71e133426390a901f641740b385752b121162266c0770302003411284c701f6560a263c18100ee129421c86e6884f10f42198439084e4f3209fc435279902fe09f80be895b1e34256409fa816027a00ad50900290c4e7b0831284f73d8413d404ba29e012a0d9c1b3252913163488090896f152c3e244ad8c8e1612249c1390a55123e3759030891b0a2c14983111692287a23bd0a72c3241fa22cd0b72c324212227ce8d1d06398c106c673041910ce21e8296879b007c1dbc20b081e083a19cc3b7067237a41388f42876f3d4c1388df48767465c286430f8afe0f7c358830f2b590836201861a839f15fc35881ce830f579413c818680030034000849d01eb38e4006c00d000203d41e6820d076610cc21b8291087242a435083b7214a191c9ce90ad0cee1de43404433841a39442198d9305ae111621d86c288671294032939d0a9a0a447458e930cee1de43268e6308761de41488e832a46124431985211c42229c46488df090e3a3a106c4c7041a10dc8539619085f10ec83f420d894a01947288e8b0a6e10d4747843b1d1a19cc14886471d0608342da857f08531a94645955f17c50f3621e800c876f401c21d86e8841b06447468e831d26081c37b85b504190ece07a8001098d0e86352958a85f710d473f40f5801a000407a843705f50e3e2bf921c85f710f417d90a5071e10ec83f95ef1bb24d6c9e384051e6621ec1d188031f060e4e1d988ec871f31348544389837a537a1bdd3fd2b190dc621b833485f710f421b82fa86db13b4af242fb866a02ec80386a9094a191c85390a5215a19bc38f87790c9e0bec8184335887242a2187c7d7077a1f62177d1ad05dd0beeaf28279229606f465242ef803e4c4c8a442af81ae0d9207ac00d01ea10ec06582ef01760abc12942ef887a1294032807101d257d40c88e8d1d1614dc1778e930ef23a0c37b849124250bbe29b857f243a053c42d8e82841b1c7c66040f5800200342528065041a572c242843b04a603d4157ce931b2604b47414253887a3a2a106c00d019610f43548001094a0194ae58485041a57bc746420d887617340c88e8b0a6e03d4749866f18c2115c61640f58a6e15fc4de40cb894a019405cc4351d1d027e13c8253252a495a034c66f0e3e4932006c46f0003003404f800101ea01a425284fb01963ed42cb86a1087a02e43fd8655261502e605c8fa481eb01a425284fb019603d47d280931f5a10e47e4843d04a210ec7e28fcd025a3ef207ac647094a03ac0348db081d71abc01593b10466107c21d80430de601ba034c4a509f6032c0a380eb00d203d421d820d08760abc134820505ae50fc2028677251e4222157c43b20a24a3c21e9061025a4162106cff52002101419c87e9201103d625284fb019603ac034830f094a13ec065853105ae0834202941480d303d40a38069087637246e9928f1bc619dc148913b1002232490a862281eb45b4034c575028e129401580e9083e459c9ce80692c0e37cc24984b081d715d40a384a509f6032c32382bd0d5e01c419d80e3087a10ecacb80eb07f611ac23d949f2b4603d4157928f253a1d7c8cb82c71ac24684a7f42af803e10e4858908509220dc44e580d10a82585485f40f58c8e376c6e9803b092249fc43b889709a2378c8cb8c808003027c00080f51f8e3ed4152d61908763ef207acfc70876129427d80cb066a3e947de86f710e644fc94084328003027c00684a509f6032c1528001003e03d4157802905cf10ec06042afa0b6007c104840f16de053c21e94c118b103d600f900b081e00a47fa4001800203d41578dc908760bbc6ee42af8aea051c2528647005603a4afa91672c0e067c94783c1029e10f424d953f055e0a4413493170ce619dc85d42af855e418207ad00b1b7215d40a3802b01d257d48b3960706f64a3c2ba84a50c8e3fdc830843d093654fcaf58ffc800303d41738dc9072600046ef42efac32374a173c575028e03a48b3819f0782053c298829104d24c5c3368673216d03d617795f501e90a9625284fb01960f34152845327fa038a160c0d1029e029a152c57500f1029e00f91c8813f129427d80cb02aa003425284fb0196) (ReplayFast.packedGroup 6 0x3ae00780f70c8e1294075817f03ae01740c941d782fe03ac034900b001e03dc21e9035038242ba0bfc0eb02fd074e9819117250103ae0e980eb02d6003c252864700ba45b2075c1d302d603aa0ead10700dd03ae007806926d10176075805c83a701a49bc80cb279a1a8c1c040a9826248fa034c069087602a40dad205001d02a603480a9087605fa0c9cdb91b86009c966928104c6053c0a888391b561fdca6080750262368a0bfc00f01ee03d65db8311004e4b349408263029e054441c858d0fee530403a81310c1102a60bf8069088610ec128800d094a160c07b8615095a0e1a034c17f001e01a405480f50806119a07ac0f5001e1aa42e682792bca172c380852d0516063c23340f581de123c83f40ef886e003a054c5cd02fe01a421e80ef0d52191c0da95e5030e09442e5870101520fec201908103264222054c17f01de12942e68069087a06d4354864704a202a40c385cd01ee16dc07a84570b32071e2569088836b003c07b81b50806071a0dac00f01ee06d40e3d081205607060ac92cc836b03dc2cc86eb206503be034817f036a05ac07741b588064002077cfeb0dd64002034c46f02fe0a1400788c303821734252842305be01a40a5945d176e03bcaea81c7036657840da84810611071e12686eb062106d614295e10a5a0b8496940699f6607040da800f03a601a42529483299a1c1c1f88346838317342528403089101a600780f7001a01a426f855b1df603540a892cd0a4e09448448559043501a600780f706b216d437b86eb0b1215bc4398879026209443f887e10aba01a403a41b588aa06d420186f70dd621ec206880304b105fe0078a1f087605fc007843d143d06d607b845506b215920bfc0f7019642142cc90b081ef03dc0078077000200340bf82830d52517424e419185da0bcc1d78218802700bc11282ed05e657c41d78012831f02d437b417f801e059e006859681ef003c0068154819710e4007c00f02fe03640658077094a01942a780c31c42063c72881e9019633340078077094a01940bf8cd101b2153c0618e21031e3944019820300f61ff443a873d0ff644fc02780f71d1a4aa4904805923ee001470582011d0602240b38e63049e0d44adc80d9289605ea0c7c00f02fe0a5c01180d9009e10f47458445276904ce2a780d9006611b4099818f0a0e0f0444c889d223e1cf403d82eb1b9905fe0068e38818704a406140cb80ee032a0b3c02f04ea06bc8ef91cf28525662009c2bb0652004ca0240e5a9ae089401681d48173200c03e400f80ee191c252800f00ca03946c981c70171039603b84a5001e0a5c032800d0322364a06ec22501c9003e0b38077001e0a5c00080dd0d5e364c7288ccd19a200ac20f8233276206d422f806f006205fc73181ab017212dc21e825b04423a2a06ec077052e0004007843b01b905fead992d282cf12940b3817f052e364c0068647005a0894a6b81c103ab107c35793b103aa53220e0c00d032338e4a6b80dc82ff01dc0324167801a129400784fb052e059c07f84851b62368c23693c082cf01dc00080b90d5210ec06e841f0466117c0378285096d0376741819107ce094a007c077094a0192006c00d086e003a060c43b0181028e15e80a316920a7c9dc952101ba343cb0140f5a15e0e5485a40559bba378c1988dda801f015414b800f01ea39cc91487fd10ea4f1c1fa40f5884e3a2a007cd93001e059c14b80f500ee015432384a508760e8c1c9844f1ce503d600784271d16364c006853709f6129403b84852b96059c14b8055084e191c21d83a30322030415a86bd17a2115c5ed40c1805a09f4a7a93ef169206bc36883b50bca0d8c15c817f03b20ca41c5837906de0c9432082f5034501560b384270c8e129402a804f052e1aa40078283296a0dec20081bd1d163a341988e9280ab0a5c0b3800f0426364a007c18100ee03d2006c18100ee12940068167084e191c02a800f03b6075c06d80c1041a376489e87fd10ea4f1c21740c1894a109c0b3818100ee1b9c0068055001e076c0eb80c103820be482b41c18c8e01dc0b38181001a036c0a381c1003e44f43fe8875278e08a41db8d5921064a3c27390bb03da3e1a114c1470c8e01dc0b38181001a036c69d9051251e139c83081ed1ee907060a3864700ee059c0c0800d01b632c46ee8dc9251e58646f18dd303da07020ebc28303ae52d4354864706f6429c1c490ac83b7003c02a818100ee1294373800d02ce109c8528ddb003e075c82c83b705aa42ba060c00f00aa076c060820d1bb23ccc9ad842e841b060403b800d05aa059a060c64700ee059c0c084a50dce00342138055001e076c11480db04ce0be42ba82af0876083400f83b701820ce2106cdc31bba08346e942f99bb20f3485342af894a4fbc5a483b505720c9c18b95b70bea169439d843b27fa128425842679b92416c790840f055d08a632384a505061aa4a5a81d706f6429c19e90ac83b7003c02a818100ee12940068167084e42946ed8f3503ae4164138840503a1075ea5a838c801f01540c08077094a1b9c0068167084e1bbc30a85fd247a02bc89e87fd10ea4f1c7f681d70992003c304814709ce4a3c2c681ed070d003e0c08077001a059c00f83b726f2168c2138615015e44f43fe873d1002232401984a501ae446415780510b1a0fec100813d251e)))) (q (q (q (ReplayFast.packedGroup 6 0x32c02a80f70b46056c116860082b7168c1e38dd881ef021c03b84a501b2019402f843b02b610f407b415b80ee129406c806500be056405087fb0ffe1fc4452815b030652dc800418381421ffc4528159259a52dc815415b82b6401c800956d2ae63d9a0adc02704d201d409394b71efa55b483f40f7a1024294804913b004e09a43fd87f1227e01d4a268127206655b47c240d980be021c03b843b086e548c74191390ffe22941298159296d021e065805f05220154007864700ee48f416f85fd052e108437780d909c64de4b0c8fed010e0ad4188825f050e257206ccbb701ea09a4ab6827f0296213c2c640cba71e017c02a800f001a129403b806900ca036406590a91bbe03dc21d845881ef0eb498587fb227e20441488077045a10f4858952102ae40dc12480ef001622b47c440d980ee019406590a9201a0eb4013826926164b343fd90370fe255b4a228074819701dc21c80648187009c8034069886a505a02fc00f0c8e01dc02c80a70186415c02f80db09c6416c0c7828880bf003c02c80a700ee129403280c320ae032c82d805f00d23dd202fcff5298255b40a7805e81973fd4350843d20b205649668381203d030e00784c8814f003c2654059801e129403b80590a620192034c35905110166007843705f50156006805900aa38e202cc0a701b201a402a800f0c8e129403b80650d6a39cc2a78291245209c43fd87fd1c1644fc39e92a900b200141009521056a398c4c0897d226611741658660814f1014034805507e901a614b8055809e003c0068077003e015400080691f6a165c36c83b7041e3f1c10085a30c0101a602a8069014d0156053800f003e036402a93b506ca0a4405ec43d20b1015606c8055014e101405e8439282a12d425c82d505cd02f6053800f080a0a22053c00d09ae015400f800f00ee0364053836523920a44282814f02a2510c2aa40a781b20154027800f094a13241cf938f096a138c5db4055801a015424e4069809e003421d840880ab003c06c8055086e0d94148905680ab10149028437085d003e0ad80bd01ee032c053818301ee173406580c3014e01a405e8647094a003c35493ef2bca10f412883b922960152007c0a7017a45b400741839b861bac1d3415b81ee032c05380bd08060e9a07bc0a7017a03dc6ee410f887a376a07bc0a700d202f400794b522d9032e05e80a72479030e00780bd07ba029e034800f01ee0034019801f01b2029c92f829308721fec3fe8365227e1cf41fd8405081e10dc02882010186032c17384a500ee1abc21e810f01de056c1418f5482b742c47c4812725d9043e99a815a81df0ab42ab92da81974de4a5a93cc818710bc37740a7801e03dc05380d9003e0c4406193b50305030e1888405087640aa053c069001e03dc06c80a7081e0d941459224814f032c061800f01de10e405340ef8196030c03b9379001a03ba065c0f701b2003c03480cb081e0d941458b4906e1032e06183ef001d030e07b8069001e064c0cb80c30872043c7c440c3832e01a40618193035e03dc00680cb087a01dc156815ba162056c976419780d2064c50f800e8327168c35181f08187003c0da8437018605ee21e90a4818701a407b800d25da56ec0f1406981ee003c03480d90186065c0e0817b087203d481b86a90325070604982932016103c1b24197801e01a406180f702f603d435784390326024c7d9900c83273ecc81b4183887a40ca0bdc00f018601a407fc4a701261372072c62701261922061c069018603940bd80cb014f03dc06c80bd001e03fc0b58f89216e054420780a681ff036400f84a5073e4ed407f417b81ca030c034800f01ee032cb128f89279a043e093810e81ff036430a858d088605449d980a681cb030c03480bd001e03dc00684a500ee55b406285f901fe10f407293cc821f4bb4a1040c381ee01a406c800f036a030c13b80cb288e1aa4af286410e0214b41458365081e0fba061c10f036a03dc03480d9001e003403b817f25da10e406181cd087a42d426a855902f505fe09a90ea826710f423040c381b242a40618f88821f06d4007810f0196511c354836c821f4d3400681b501ee01a400786af0d8a4bb413b8439087a3cd485890a5201222dc09940ef887a031606282e48187153c06140e581b209dc481826f07f204c424b88ff0286159205ec04f00d2003c07b800d00ee191c252802d01de535c065810f026a02f400980e5216e060c20f93b1299200c406892c92161043e06580ef29ae003403b8647094a02f400980e5216e08448544013857a026c11282830d52004c17682f308160f2414080430575039684286ed206d02f605e85ed01c902f6016822504ea477ca6b92a5017a42dc35493ef06de0bca05ec4a504ea508c016810f044a02f43548189032d02f607d80bc81df03bc0078193296a05fa0c9c00f1412003c35f802d03260704022800f0196286c07b800d0bfa02bc11c83870e3e075c09381310b1a06c430441d7870e156414184a50802075c0a58aa10886160a0ebc60901aa075c2c68143124d075e0a892ef07c90706126800e8327003c0658a1b015e063a0bfc0cb143503ae9dc858c80d303ac0bf806901de003c07b9007087a40c40e090a480d305fc0758069001e032c1ee800f086e429c3578233083e01bc22f90a904f210ec25b417f836a) (ReplayFast.packedGroup 6 0x7740d2814f11da10dc3fe907f214e21d4a1341018406036402d81010d5210f485991191f160fdc2bd94d1027a4cc43b382b709ca0b1c86041018406106c208857b01b20fec02d804f004a01dc84390b920be082c8f58b6f0fce447c438843d224a1ab485980db0201080e000820301b24282101c05b009e4ff410183fb00b61a8410982190002415416b9004843309f492942138d4209e4af2861929b1080e1fd82030d42016c000902f01264014108c4370b460f5c84c420380b60004101909d002e4152101c05b0066013c21e837b03ff0004817909d2136428c14981f18cde50da02dc00103e207fc10180b70422016c1fd841f082641f484e942710e621ec89f88032276415410c902f2502084c8024219887a1aa400080b720fa00ec6a88d4f01b2061ca7d82790b9606cc380852d05160a7c1de807f223a08840a7838e80b708440f881ff0406036405b8001087a0e8402d843b0432086c1149453213a0884a0f82410bcd08a605b95ef20a9088684d90a320fa538c84e421b816e1e0c0de91970d961b6c31e90552bde0dca10cc3a1087a036405b862d03020a4410c953f28f24d1c8cb83b912f626244c3833712f108661d0843d016e000484d93d72145016e0ff820303e20e8421e821101b202dc00086a90d42514c82a909b21464274148877900b608644dd89ff0bd227b210cd53f28f2465c4bd89890f4e261a02dc0b707421a84a2986a9087a036431c863700b626244c589870f4e54fc4bd405b816e0e84a29843d01b2000403b82b5221a10ec02d82190a1609a44ae9479058508664c189f113e651e43c789f4842307fc10180d9016e083600090a0840707fc0008dd70af603640f8820d04fe084414c83d50d5210f4a6c815f017616e4af0878b22fa080a108c20d04220a2c06c81f100ee04ac1ad8dab010a22c431183dc842307c413f80d91bc207fc012825516920a8c10783511b720d6c6d58dc904d201d404282910fde22c488d862326863762106c1ff0002375c2bd80d91bc207c403b8dc3052608341078dc904be10dc6ec90150c460d6c0018daa841f1aa4181420d8af60ad420595f105320f5414286a9087a057c05d9179233e080e2518de283ff48f402a9175006d07c621c8a1b000210e484f8439016e377a0f6c6a92989079634680530c85037e06f867c83c30f0c16d4047805e079402381e0832705640c994a283d7034429c41e38002519a0edc00120f9075e0008e8683a310e40e4c0912799038647380e104e5070682b91eb214d05fe05b8036825f43ac0bf812e818701d421b80c283730dac3064145828a461a0dac41d01e211c20cbc4371e65064e29e940e814f029c0d141018a3604020c8c43b1d35063e2df81fe83074a2ca8c8f8c82fb0564a8c417b8002058621c909e827300046eb40558c0e000602a84370001028e04481390d520a0c017849302c2028c10b819080030004060c0d91d21016e21e80c080ab036400090ab02f6016c9fa805482f700040b3c5b101b3152c06c415b9fda4d6c30441418c2a12447f641018476253a07bc4392161029e16081a680b7000402d80a71f9503262ca8e44814f10fc02d84d680bf100c1cc405b8202029c080805b00be10ec00080f71f16421c859914528a255ca063c4371f0502ae18f831b02fa5382043c4370b55016e080805f087a0004080805b00be10ec84390b30392378202dc10100b6000428f405b82020154000807700b602240a092db298200ac98080c7087a1a6413994d308f60c9c19580c9015606e404340c7828253cc95793010056530496d80890cba4054a66836726b214bc23d920d29a61b9405580c7010f0ddcaea405b8002017c21e80872166000479d80250262016c23594cc8203152c02a40f782a205647d140d9887e4e3a05ec49b272a581a053c43d00bf00042d8405580be0154043c0011d21017e02a843f052d0176a1e93cc8047008c0108e0480ab10e450f80012879003e21f805c801b10e43464001801a015402f8077094a1b9c000808702aa003c7e184e3054a3f1a043c05500ee129402f81670dcd01a62cb8e3880bf015400684371c71003e02a800f001a3ed202cc28b05461af202ac055087a01dc252805500b201a40328087014e017c0988343017a42bcb0c81d0817b04c405e9033248e07aa05ec6a10701017e02a805f017a032e21e8f34817b017c053808700ee1294034806500b2015432380a10ff644fc05e8f372c3208c205ec7730d420e04a39858b1e2d029e043806900aa017c00681e31e660d0c0bd408780aa003c05e8077094a01a4032800f00be3c8409880d500aa4b2401d828880d3017c007800d0c8e01dc053829100d20354043406980be0ea202cc05500be129403b805900d213ec032859102620d0c21c942080d3129403b8069066a019202acb05279a017c30480d5001e13241488055247a00343238077052e04c404386ef01964de4b0c8fed06861252065c131004a13240658fed0152491c2c685f90621032e2458bb704d2110c03a86150d2e1fba043c4a509f611b4242897f010e241a02dc0d500b5021e88382b906460c54080405f810e10f402f815b0196586489d8305215d032e02f80d902b6032c0c1847700ee191c00780f7007a420c81584af210219cc2318287061a052c3b99430830710ec043415b81b2)) (q (ReplayFast.packedGroup 6 0x3f2a035c051002e00047e0805d00a2005c06c80a91f9610dc0358039002e009404a8fc31f6a15b489d809d0ff61fc403a901505ed02a601c8051002e01ac35495f3093901ae00b859680bb014400b8fbc80b71074ae4405180b600e400080d900a2017485080fb00d603146f0406b81b203ec01d81310072034c21e90b30b9e4b1c21c825b0a9242f494390c080bb014401d805b0072017405480f7083a57240358437215a504485240f783c602a601c803b000202a401c80c5abe61aa4229405d80a200ec02d803900ba0f7408785cf282210e412d8de3250e377a02ec05100b6000402e946725f20fbc069803b02620314230843728224b1c21c90ad0a6a176c85440c580721abcade8039004a0fecb0b813280bb014497c8039004a000402e83fb2c2e10f4857841b21350176028803b00b600e4000805d015310f484d85cf282210e412d90a3250e427a02ec05125f200ec02d805d26d200e435795bd01ee504421c8431217d017637a803880a3036402d80390002421c83e843720fe15b40548dd300ba40ac1498439012601448429001266a420a054c00120fa0364843841d087a57240e3908080bb10dc83f80d9210e016c01c80330872421421e825121025044844405b80b6119c02e80d900b610dc098807720ae10e48549247025640c202ec43700b63e0c02d80a920fd016e06c805b018a01ac0b0805d21b2016c062806b02c201740988025210202843fd87f1102201d43a581c3095d017601c856d02620094054913b00ba1fec3ff87f11022208403a825b04d205f4098801700ee40543b984d51ece3e147c38113030505f601d8439015200e48588f8928220b3485f416180b604c40ed80a9248e05ec00080771f0204ac817405d852219cc02e40c5818a00e484390c101520b347c540c580b6421c098803b018a00e4075c43d216503160be92c32571016e02d906100d6417c828803b28224162035c43d0071016e01c843d20a200ec01c85310d4a1d9c320825b0b9e4162022c6a524d100e600b80250072059c022826900b6055409880750fde447c89d824c80b7005c0aa8039008a09a40b38017004a04c403a87ef223e110c057404580b601145db405b8072005c0aa813100b63fb4923831080b704c40b38039002e0094188844304be44840574045802e01dc01c82bd00b6015406c81af08720554062923d279a011401684170dae01aa062cfed015203aa057c4d70142185201cc0d90b6200e405740bb8cd64852057c01702a900e650f84c9015e2edc01c8fed007602a4014858d062210dc2fc86ee807302bc5db84430c2a056403b8017259a0c4406287fb00fa0a2c09880bb05460e1c2a48038818b185440884370e961bbc062858c815f016c91e813100aa02bc0b08fed008a105c22192c10c2a03440ac93150ff61ffc4088821086e1d2c0c586ef0c6a16320b0c05b247a08940168283015e04c406c83e3015244942c687fd03d221d49bc92a5086e01742da94270dde17cc0a18a3c80bb44942da92f680b7287c02e805b0fde447c0b392290991016e02e803301b2005c03b84d7099204c402d85c70b1a04ac12f831080bb00cc00b816709ae016c2c6805d176e024c188816126f2287c028828b054505860b3805d176e024c1888439279a1a8c341405d80ba4de4a5a8a1e80bb005c26b8167091a01460698033004a44f41b288010ffa232439e80510be61784329405b82a2480c95e4029852644dc9404017887200a400b8a1a8053005c21b86ef002e000430387e9002e016c2b890150b1a446430a4017886e005c02e802902af03648554017886e005a080c6a124a5005e00b81010052415c2bd81ed08a6117a07dc0d907ed017621b8156805310f402e802909f6036482c815721650176080801700b900a608080170052017607181ed08a500a607d805d020215ec06c805b20be416c298843b20a2101c01440fb82023fa402e8101053214c202ec0fb09f6055c02e40fb89f6058400b810100b6446407d862d031103ee7ba80e303da03ea0c4c05b223230d20b0c15702c10176080857b0872405402e416180b6446406c8f8a82af040400b805b006610e489c82910ff620043f888c902c206240ab85c706b60b3407d90bf2b7a19dc90a90b082af0af41348101002e016c0ab80fb201a4ee4ade8f89223242c20c4c149020215ec0d6416180b6058401991390ff61fc41ad85c704d2097c4088439215240c47c1939f200d058621c90a900b600cc89c880111920a4415e810101b201dc0958161214e10f41a490a509e242b20b0c03322722004425820b0ce60d7c818410183c600040808f810aea40540bd410180b6000488c80db887a426a00bc0170202000421c90b70836427a00bc10107f6016c06d8439002e01720afc6690ac5036e06d8101087e138206dc1010a6204041fd805b0002036c86c841102c1036e77f86eb087203ec806903704ea036a080c1010406106c208857b07f6057c37a802881b70bbca13402981b2016c03b8029002e4144a138eff10f63fd440180db227900a602d80251ab2420c6ab905b245200a43fe887526ce16cc2ea83fc82bf0404101841b07f6016c0af83ef002e12ea0afc1010406106c208857b01b2016c1f7818903ba0a140af418987f6009421b86a920fe1bac8a49031030e06220eec3fb09de) (ReplayFast.packedGroup 6 0x97c8028093800201dc0628f30807b0154001c003006e135c00180170c1200f400180370a2e059c05780738ff61fc40398127026a163495b86ee80e701dc06c816706d23fb4078802b248e0c440358bb72c6a4de4a2a829d07f64f3491b80a880d7009ca4d403d8992000e00180fb086e10e482e813320ad000e05b8439000600f47e4843702663f0a01ec0171e09000e28b80b70872036400b8077007a000c12d826904be05142b68cfd19fe3ce478b8f1b005a0a5493886d08007014421c803d002e065c01e80d9002e3cec79c829102c23be417b8002807b036401e90bd01b204cc1fb403d82b20a4405087fb0fe244fc01e92cd04be092421b800500d601d41e58133200d00f605087fb0fe2036403b843700d604cc8188073007a09a48034073a06200f49a6812f018501ae09c90a880a310e403580e102ea014404980f91f110146039809301c201ac00b8437018e1aa40288fb31f050146070801700d610dc02881611e650146070801700d6024c0398437018e02740288077014602fc070806b249e4d3405340a3a49e354c6aa86a90c8e15ec14c80a328b2429c8038eff20fd031e7ba8f21249e415a053c09d01fe0142039c05100d6027407080930226031c0ba924f24521fec3f8801f086e01cc03a826904be401ca01903080e710dc028806b013a038404980a70226031c0ba924f24522004464803300e6087c853841b0d4205f433b957b215905f614894390ca6485410085b3078a42b20bac06b01c2024c08980c7028a05862b69014828b005c0cb40c7802e3be406381338ada0172089c4391f1210e407c8439002e3ce207cd24f288d02a65a481af0a06006c0fc82b8814f01ac0708093014e10dc7c2924f2149029e00b8f348127038404e801f006601ac028801701261fbc3f9911f0e7a497c89e93bf11da4bc4145814f014e02a478f8f0d04ee15ec1ea82e903d60692054c0a7013a024c3f7911f25e24efc07080a900d5029e053809d00a2024c3f7911f086e0512053c051013a024c3f7911f11da053c97893bf245201ac00b80a71e5206847dc40a781c201ac2b6809d00a2024c3f7911f24524bc419d913d05164efc92f8017014e02a60998fc4814f341478f8f0d07fa06dcb0540938212038404e806b002e01dc04981130ada05840ba829907aa05248ea80a7034603e41fd93ab2b1a0efc05482c91e7905d60b080171e0a0584089809301c2027400b81270b8e096c21c8f3902d71aa4a2e416181c2044c035856d01260424028864700ee11fc347814b10da04cc1d9877302ee165c0a88127145610e495590be826715ec07695ec822701ac0708093013a10dc02890a5277e1ff43ff8875114a044c85391f720fe0cd420881ed0bae3f0c15490ac822710dc14c8fc3055210e485694470af2176a049c437002e044c7998051013a007c21b8113028a1ff439e813301c201ac0b08439215205ac803809304d208141aa9031287e429c33b81cd215905ae076860f038210ba0b0c1130975051691493bf20dd04ce089809d086e0424028864700ee05dc0998fc3024e171c21c90a920ae097c1349031007a401a099c109002e3c2c0a6817482270384035856d022610ec09981398296461a099c0e1013a01ac02880171e6a3c847828f2d095a041479e957d1e6d044e070806b028a005c21c93f51e7103ee00b8f2081c302740358051002e481409c8113012610e40708571184e05242e886790bee3ce42dd85f506aa49cc9bc40e1813a04cc63f93bf0ff61fc4089807702724814070801702ee03ec2e285bb024e09a42e340fb829603ea089c0770266481408980e100d6005c1fc8c2702ee10640a58174827310e49e6920500d6005c1428773250e04e4a7c8608827331fc04e8133277e1ffc452815d240a0384028801700ee05dc49780731216052c2e282a90ba504ce070858c8227005c304920501c21634035847f01c201dc1be814b02ee03ee0ba815481cb1dcc28940e1813a01ac0288077240a03ec087808908fe0384017934b299a10e4072410f802e182207dc06b002e309c304409da47a0e9c8b6809d0d523ecc1ee409d9bb602743fe88751002232403580511b92043c6ee80fb0b6a15e410e8de2821f01ac20d86a108be15b41ee40fb852200ec1f186471bba16d433983ed043a195c6f185190851027604e803b00d6376c95c8db1184e0f7204ec0171b4501ae09c817b00a201ac000809d20aa03eca5a900481f7000404e90550c0e024c81780f782d6078a04ec001003e00cc91482910ff620043f8884b013a401425a8269040a01d4a1c82cf086e048c33b81852132428c9478fc0813b000430386a1042101ae02880610c8e000403b909d00d6401404e9055043e097c062c03d205d0276000805100d6401430380330c8e1aa4141809d03fe06f40c3843b04410276000805100d6401430382fd28cd01ae0008607213a3bfc21d907c80c3005c0008f3080a3000406c90a101b210dc02890ab02ce15b421c90bd00bb1dcc4364051802e3cea01cc54900c1005e01c843b002e014404e401780a2005c0628fc700d601748fb840710f6200c89e828b0dd63bfc02880170b2e07147d240c580a2031400b849c818b014401c80170002165c0628fc10d4257da062c41b1f8101ae028806b002e36c2054d19f0396143204ec01701b2))) (q (q (ReplayFast.packedGroup 6 0x2a2057c017005215ec02a817f0a2e024c00180af013e1de429d80b0815f024c02c8291002e00a42bd80030d423a4c28b87790a7619dcb0e4059802e00a42bd805502fe145c049800300ee364405790610ef214ec2a88e1f090e016408e82b50f122f92058c23b03722d3c2ce91972a7e2d2c5a687a7164d02be00b805502fe000c014857b012601dc1a48769014e08ec0dc82b50d7a02a65888501162d026e0018e72802f026c0148003014e3a4c04d827f0146056404980550052000c03b94c7114222ac4088803014204ac21d8e1f1cea04a49f681110076005a053c6a504fe517a04dc003013614f471c409b812601dc02a82b500aa000c35e802900c239cc71c80a102b21ffc45294c71d2615e44c0409380063a4203fc6a128e501560018055018101c606c8eae80ab000c0008e87005210f40018e8b0006024c04d805529461ff43ff8875114a01c403f91f71d0501fe01485790006176c74640558066024c02a82930052000c053807f0ffa21d474191f71c720a6474640a78126000c741814f00aa0a4c01486a90006028c14c857b03da3a342da91f716fe21e474988c907be19640d2877709de1f5a051c0031c71026e01480030136056404e80b71c7102760018d92813700a4001809b00b6364a04dc0550526027ca6380b91155024e21d802880e3000c0ac809c80ab01540018e6280ab0154030c00303ad01560148055000655f47468003005201542eb805b272e55f4030843d0d52172caf2870104f214b4145807107f6024c0ac807f0ffa21d4a138e828127000c9cb8d9b1d3649bc8fb40718052572402a406180521aa42e5805500c2579438082790006000471f805b0bae363471d957d1c8a01c4145852c80e302d48fb405580c200a413c8003012601c410a82570516006404d80551c9610ec09087790a7638ec0a7852528a24e1202ac159013e0154a63409f80063a4a04dc003019e026c02a809da98e3a4a02ac0551155026e0018e4b1eb614ec27b40718126191c13c80290d525794a0585cb00c201c4039863b036613ec00180770e920d8c067817706ba0dfc04e8cc51c961de404f8a2b2342026c4fc409d80521aa42e5837f06c601dc030827900e605dc04980cf0c8e18ec04e409f8ef22bec515866f1c9d02760018e211d2604a43bc8a2a813703cc0f7409380e601e60018e8a80e710f401440718052000c0008071087a3aa2038c00300c2000471f8eb10aa609e432380290d5213ec28b87790c7616040c98c8f1b2e19bcac48eaa80c300a413c86470006000403b843d00e201cc754809300c20a2c10740618002000c758853b005201e412b80190c66389c21d81211d2e053c03093848127000c000803b072101e600080031d620d441b18e2702ba57643198115114101ce21e86a90b9657943808279053215eca72852d076a121c1ea837f03464eac0d34071887a09e435485cb2bca1c04a05958d039e0c3c08c862106fe539202ec3df02321b04146876928ca0dd202ac8032629014620386ea809b0a4c97b9302808300ec026960e80630a4c13593028053000c14b401786a2043498240138006036474883fb083610447468e8322d2284c1f58e6305160a4472892251ce5000e009810f086e00a400b800300a21bbc2af805c8053004c02a40178872286c009c003087a0142001c02901b216c400180292409000e018801700260da40788003056200a461392b726f23fb42c684d7143e16d48a380f5024e05443fd8279235e20441fd81112b5648ca018c01700260da40788003056200a415e809b044a01bc1fd93791fda17f437580dd0621005e00b86090053004c06c8003002e02dc02d80290ada024c21e8f3b002e3cd478284ad1e7900a621b8157002e004c001843700e2107421d8f411aca06d407889e52b8a404cad58031008208bc0148439207a027c8664071886e004c06c8003002e01c479985b50b9a0f8c02d95c5048242b4337843913de1aa48544071886e429c0018013002e0a6c7994061a8a2531a009c0a30002181c03080730486191c001800100ee10e484f843b002641f40e9900480c301cc14980610006000403880e92bea427483e803b0b6a01e4851866f285a444c80283fb08e101e62bf807928cd01ce0018001205e10e407b909e807b00b405481af0dae57a2001c0730006005c065803d01e201cc20e80032b8a27940208093013a11e4053845f08a6107422f86a527b60fca04ec03d00e6024cae2841d01e248dc015800301620274053c56708c1027622f84f9232a1a942294093ab8a10742b6847f2aba117c8cc850c80e7024c01e8017006e182426484d706d20a447f680732249024e06c85b101b2000c075403d8002181c001800101b5000e000800320aa10dc049803d0006005c00080d91e6242647e090a1028e15d40748291033e069c0a783c1013a427c336826d262d0276000800301b2428484c80931f8200f400b8f31028e15d407481a70782067c0a78291251e02748518677262d024e0018093014703641064093800605ec05087fb227e20443f8829102b206040018517002e000403b809d086e028c8028f312132024c12480ef001622b47c040938002005c00180a10ff61fc40ac84370146401432380928147005c00092cd00d6049c798902f213255b47c0409d8c8e000c00b800104d2) (ReplayFast.packedGroup 6 0xe421c846f103a0e1c9e694ab07d2181a03cc29700b2045c01b84d700f216340938073000a0c4403d8083011201fc5db4089852e17f402c84bd143d01fe03587ef22364b5c03ec44b0c2901ee015846f0166016401f801b00f201cc0028117006e135c14b83110b1a06bc0938bb704d2518c487407980b200fc01590d72a5e00142748089015a4c042fe92d1062101ce02c81170991001602c8117099216c4039829707060a3c14b825f08de19dc03c83c305a610e442393cd0fe244fc899800500ea048c0724079852e016408b81de80ef0c0404c4073a71e11bca66846f271e11d414b8059022e00dc0aa8297271e097c237858d0c2a054c3fa85ff0c1101c65db91270b6101a6226805880cb4ee40a6406180c219d41ad85c480c3018433881250bb901861ad81270b11016e11e874a80b300043094055a41e1322028c2ab128608dc19f8345069a257c4b181e112e5013e79c84df012218ba023c5a3008d00860108096809b48f430a8609101e1632018c4a1272a126ca4f83190d9e1ce450b8031189e130c5074031897e130451040298052000c333803108bd01160008ecc80830004773403d80023b8a01dc0011dbd00ce0008eea8063000433b85731ddd00a6220801d80023b5a00bc0011dc9004e11583068007000477284410ddd0006001800108663a2a000c003052e000403080930026005c0018e89249e309c7108e3929461ffc45282a90d1e3a4a009c061000600a46c9804f000203c420e917f0a2e10ec06692e8800300a4030803d000218b4009804f0ada10ec018801d0126010401d804d00d201dc28b80ab00c20364001804519ce050c019404d800638dc830804f00a2018201dc003007638dc70f803920c100ee067800100060a443368055009a38ec725803b031901560018f5b008a38c2020c001007a004c21d801d0126000c02a805901360a4402d8e23008238b202dc0031c7218747414059aafa018202ac2cd009d00cea218363070a01648f1401d81b2000c74880030876004c739806102fe013c00e80330002000c14e8d9d00aa15a2019c0031d050076000866d0522000c9cb80610ada106c03d910110021ddc42588c9003a532c3558731006616cc1e082d90c5100c621d80130062024c0018e7300061af4000806102fe4e5c03d88011192013c2b694cb11be1ddc00e805b1d06015606c800300a9016e03083d900650076000866d003900c606c80031d2210ec0308013009e15b4000862d00061af4018866d00b638ec130803b142a0a7488083c101921ddc3bc80331c95016e0008013087600c400186bd262a011440088c92996018406c80031d063a4cabe80548063000c35e8061000238dc7308e75262a00c44008e7d119202ecabe9060809b021434a4013809e0184001804d00b60194ac68d930002004c030406580c2013401e805b2b92000c1fd8d930042585c051404d81b2000c748800300ca013414c8e38809b01340018d93013e10ec0018e8d0002000c0af8e8280cb000c74980518ada12b2026c56d01b2000c05b8e911d2612b471c403d8006382a019c6ab23b500060018e8f009e03640018e91005201842b680a9005210ec0018e830052018400086a92be600cc0018d9300063c02000c0170006000403b803d005201342bd804f029206b2027c01700063a22022c0450141013606c80031d22028c0018e73005210ec14880290066005c001804d1d3244ec3fd913f289a39ac0538eb90cee567c21e8eb2809b0a440148033000604cc0b0807302d201f43fd8811227e513402680a70702199c03c959f1c621d2c70b404d9cda38743a58e06806700a4057800300663a3a022c801119219dc14892148067005c001800100ee00cc01ec06500e100ce00b80031d12000c0588e73006602c404980d900ee01140278667007a0134028403d883a00f2026c003009a398a028c00307fd013e0228093052200cc20e80b10ada0364001807700a256f415a913b1002212c464804f17c601fc04f80b508d218fc31e825b232e30843d08bf2816b16d410e807880ff0f8c3b3926900fe11a4a0f85f0809f000c339804e808b024c00180b50cee19cc21d8e9f08d2011205ac093052200cc05b841d016203640018077016a10ec02895bd032238ec15a815915c205840bb40b580061a9405a843b1d3d02d621e8033016e1074058809301b2000c03b843b1c763a6c050803d100207d4732409d8b3e0f1a019c033013902c601980030d5257cc6c9409381b2024a019c0d900063a44001803307fd013e23483d6806715b406c8077006609f48b293ef29ea0ed402786850572175419485f500a218dc286824508f9014613e945c809f09f40b540338006398c0278003087a00cc04d867309fa3a2c00e85d71d0500ce21e829305060144943843b0066000c0c881f11d3d02be0018e508153106c1cd409781a6025a02cc3bb261e0ae200bc435002d015674885b51d19005e00b80031d1d005e06c8003002e01cc745404d8b6a013200bc00300023a1c02a802900b2000c14381011ce602a400b805502fe024c00180af1d8636743bc86770cc502be339801d80063a4c00e8d92815300a400b805502fe024c00183490bae029c7318e8d1d0613f46c94059802e00a42bd805502fe024c001807700b20a4405783490ed2029c11d81b9056a)) (q (ReplayFast.packedGroup 6 0x58404f401d80b21a8420f95f700b21a840498131007a003c06a801d006e027c3b982cd28e601fc04c93e7231601aa003c439012500060498059007e010c0f988f7008a00aca15803b03ee13a404f800100e6049c003801a807f016421d805503e601bc02c84a5000200fc033806500aa0c9c03180610aea15842508073011e00ec03f804500821c7c06a80fc80cb0c5c39d843f0d9a21aa030c413094a0c9c030406388261294193857300c312ac21e84a080ab016401f8001094a0c5c1939107008e0154031845f00c2019402c84a5087601a434d91c3011e30a4236801680d312942e180030d9a1cec614846d011d018601f806080cb10ec250406380c607f402c841300aa1294883803f00020c9c032806780b6024a032d331087e390a02dc437002d015602c84a5220e07cc0fd8575033606540cc809300aa0194178805b058a0072032c05903e61174af4811a80b7023c09b801680ab016422d8059094a441c0cc80930afe0004a0e819b0aea07cc0fd82f100aa016c1a9817280b7025c04d8089026e079a02ac45700b100fe0f981f7008600fc01580a500cd00fe2528001007e01642098055087e170a01fc001094a010c02c803f23ba10fc43580558dc21b34244403f80aa129401f910680ab07cc037403f83e6010c0fb802b014a01b2000c02500aa016420f800300b6016401f800300aa024c350806508720002032c0590aea01860a4850e807f016425281f703f607cc0c7800300aa107c2e08321064e550403086ab0c0a011402385750cb601ec0238059007e01042a087791902310c2598c9080c301640018055083e016e071804480ab01640f9841f094a0604190831d06520c9c30181d480a7011c0204051887a0162026c7f30e7a201a023c43d00c100fe220807e806f054c02d402da47a110403c402788820282010c021006d009621b80928043045c02c401b887a0102009c0e700fd002e21d803a80130a5c03485b100b2002c009831104be0022009c00b09ae006c012809500262edc028846b00b200b413693cd2806011a005c46f003648f400f84d7004a04c42e387f300a211ac40480212576163400580830fee20e4013402d80b201549c74027a696050c1889309023d009626b801b247a004c5db85fd0c12009421b86ef004e171c21c8127279a163404e84d2804f182426b801b086e1bbc0a5805108fe01a42d8805900ca3fb421284a900a6132412f891900e20c42012c059172a182426b8051003648f43f9873d003e47ec303847f08dd002600484c8803701a40098bb700a2135c00d8609004a0c8c19083150bfa0b7c21b86ef090210e49e68287013a042a012c059022e13245db802d007e16c42fe827b0622097c14784370dde052c0d884390b1a4f3409382872c620acc523401b89ae004c5db8051143e18b404a802d00b200fc23585fd05be0a1c0128311035e091400d8465082a50042fa402580b2045c264808b004a04c4016825f00ea1fdc3f9884b1072202405182490402002c0d4807680270a5c0e880590026009c14b404788960132013ca1f008e01f414584c909ae09a4038802700ea1fdc42580a705a20b4c10383c326f207341c340a78cce0e04237407d808e01f412a827f143d01f626484d704d2011c038802700ea1fbc88d805906a20d8c2c694f700f901c6093813502621634377956d0c11011e0dd84d70622011c26480a70c120a5c0988070814f0c4402384c90376014426b8297014e1634093807183a201c2053c25d00b205c430a84370dde4b6c23f94c106a2181c0a794410a8620dc4528523088e0502028c005052d011e02c8447089a3fb402985b0800b4e3c237800509ae0524072400580a213240028127008e1632028c05902ce01440044065888e0162028d38f00b2059c323844b240a0f5414281492ab61dcc9d29493290651742b88499070d011e09a94cd0ddd004e2d8800980a62e52002c1810bfa0b7c02c8005057a002412d826904da097c5db81c9279a0c442d680510b46029c0098047078e0cbc03283e1122d014602c85b1247a4de40828b948013001491e80590b8e1fdc4258b0503924f3400480a300e20c4413f82bd0556250c11d82370696173448180d300a1028e0e485b1279a022c16882cf0ce6029c9bc408b839216c404593cc80132c140e485b1279a001491e85c70fee212c102820b176e4de4053800905a6022e145828f0115002658293cd000a48f41028bb704164de42d181c90b62171c3f9873d0fee20e400f86670cee0e1c055864504fa0c4489980090146181c466920481571d9c23740a78b460f0c2ec8386814748f402c84a523f6267c22385bc8003000476740a1800233b204fc0011d95026e0008edc81330004768409780023bc2049c0011bf1023e0008ec681130004764407f80023bba03dc0011dd901e60008da080e70004774400580d20012030c44b00b10016002807300c20a5c237814b0246016408b803705be17f4188807b0fde10e403593cd00f22eda03dc14b0c12050c2c68059022e00dc26b911b0e9601f203cc27f055600fc01681af00ca0ccc122801b289202741e3808f02f1018614b807300b2045c01b84d700f218240988005062201842c685fd06262edc1348a1f04fe243a030c05900fa01e43048059022e00dc26b85b1021201843a581532236) (q (ReplayFast.packedGroup 6 0x3fb400686a126b61852005c011001a131400980070015004e00393788003001c000400d800e011c0df83a50011002e00185b100023fb4082800a800300040044005800a1822005c007001500160018fed001211bc58293cd008e18540a38021005a024494785b1052e0e1c002812d08fe181a000c001020d002e264800180021104023800f08de004400586a3001a1d9c00b400d801a003c00586a3037d00360008009001e002c351854b001a11bc08b928f07be15dc1d583b1028e2cc4395873309121b74999878b0d0e0692005c003002a2edc0008117001a1854007854b08de181c016800b001216c49bc8fed028e30fc09680d12c2a0e1a005c0010c2a0064007854b001a11bc3038117005a002c32f868b2106021401a93c7025a21cc85d861104a21472005c0010c2a003c006854b0c0e045c0168209001613fc02b85ea8017000430a800f001a11bc303862d022e00b4005804f09be04b42e986a702c9002e0008117001a10ac11f8615001e152c2378607005a035c61f800b0a4e1364128926528364222005c0010022002c1ad800f0a960034237860704c6004c06f8149050a292a00cc00b0b19005630a8019002a000400681170006181c0ad802c803352d40074015a6f20004017800f0506152c00681170b9a10b422392a500120004007854b0b9a00342238607022e00b4207861508de051c00a80bd251e13fc2d3804b057d0056000800f0b9a00342238607022e00b4207861508de051c05e928f00964a5ca099088801f004421c800e8027000408b802d081e00441318209009a171a007c0072799003600084410022074400084470022004c043800f001a00540dd857107a1004e008824d0002045c0168019002a3bfc9bc400d803200442b58001001a005408b802d00263bfc321400d801a004200ad38f0b622edc0008011086e00640238117005a006c852907f002a05b45bf8624803700041418047022e00b49438fed0c2a4de45bf8386802b0004141800f008e0054353857d07be564c02e811901da085c11193ea8033004c0088a1b001e011c00886a30692005e09d8382802b009c16f4013887200460008441052d002e000800b0022005c0038117005a011c2238e8b0cca0f3c228844d16fe19fa005c001089a00040058163001d002e023800700160054004400b8002004c0a1811b008e111c0468083002e54341a895d125be00440038117005a002c1ea80812b620a2c0818341069651d4359958305e6096c00d400b808e005c0038583202a002a00ac0010022005c0038117005a005432880010d3a35846ac8b7f0cb9004600c8011000e3a2409f8047000e005c1238664803300440038017046a001c0088047086e10e412390a88023003c0088019044e560a00cc001003a003c040828b2a9e020c150886f000e11342238047002e045c0168019006a007c332867f1d1e398c2ee83d31d1602ec30888c0803f000400e8011001e0204153828b088e011caa7808d0106005ca8283510542058c024800705be113408b802d0036096c34f83db0d120cb200ec0111f65006e00f8019006a10e4313864903561f7c125401989fe422427985270c86115405d88cb2a3d0046000800f088e011caa780cd011a006400880172a0a4604150813d010221bc003844d02c6045c35182e105ba0b8c0d1819d0ae2040c303834f0682076400e84ff211213cc2288f070ef2006c5e484b317650076000800f01020b74170954f003200440b1813d05c6067404681a30ae2045c43781030682076400386070d46020ca828351054200b401a840500363a3c731802304ca0f4a00dc001001e020416e82e12a9e00640088163027a0b8c0ce808d034615c408b886f02060d040ec834f000e181c3518447008e0334150801b0a1210941888b8f04c61a7c324401b8002020416e954f02c604f4171819d011a068c2b8811710de040c1a095068017001c582800a802f003c000800702c60f7c237813d0aee068a009c00708dd003e003800880170794000400788820002001c4470003016421f8059003601640038001002600f400b800b0a2e003c03d841f0d4200dc1f18025000600a4015803113a1003e02c8001002e024c009800f00b5005e02c8007003a00dc1f18093002600b401e8033004a014403d80170082124491880450aea051cacb928f293e1ae403f400180ce00dc0038013003a0164019807300f600f40008575028e014c94c8877112e143c947846b00be01fa000c059008a10f4033803300e600dc009803d080601ec2da83e30126016400e8041092248c42a188a3005a027c00094c125ce30dc22b816e800300dc1f180010b9100ce21f80588027009400b801d08fe01642b691e5012610e402c843d0082005c00e8059249e135402c843f00f6007492781770ada11fc01988cd0766004c022400b80b21244005401d804a005c00e8007800e00ca00ec059003a4fd40224037807610ec02c402b80b2107c2b986ab08bd007600380330a960164003803300a2023c00e802b087600ec2b6802d00f64be405480728057001c0498051011e0074016804100b200f4918800a803b00cc0208059005600f421f80d50a860074039805900f610ec01d84912532100c43b8897099e0d5c235807f0ae64c7a015c04100b215b420e854b00f6117c352807f0072) (ReplayFast.packedGroup 1 0xe1084377800f0002000c2b685710011000e00387730a2205240044001801a002c3508005001a002c35086070002011c001800d0d42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32261 : (runProg 6 (evenMask 217) (s32261,get4 s32261 0) p32261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h94 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R Z7522 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z989,(R (R Z4903 u8 8) u72 72),Z989,Z989⟩,⟨Z1825,Z5677,Z1825,Z1825⟩,⟨Z2676,(R Z6901 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3691,(R (R Z7736 u34 34) u98 98),(R (R Z347 u69 69) u72 72)⟩,⟨(R u94 Z1132 94),Z5151,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2162,Z5822,Z2162,Z2162⟩,⟨Z2876,(R Z6980 u70 70),Z2876,Z2876⟩⟩,⟨⟨Z614,(R (R Z4735 u8 8) u72 72),Z614,Z614⟩,⟨Z1307,Z5317,Z1307,Z1307⟩,⟨(R u38 Z2343 38),Z6202,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 Z2977 121),Z7185,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z777,(R (R Z4819 u8 8) u72 72),Z777,Z777⟩,⟨(R u94 Z1537 94),Z5440,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2484,Z6702,Z2484,Z2484⟩,⟨Z3240,(R (R Z7355 u34 34) u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,Z7570,(R u1 Z37 1)⟩,⟨Z1025,Z5051,Z1025,Z1025⟩,⟨Z1864,Z5737,Z1864,Z1864⟩,⟨Z2693,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z495,Z3752,(R (R Z7752 u34 34) u98 98),Z495⟩,⟨Z1177,Z5175,Z1177,Z1177⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨Z2897,(R Z7012 u70 70),Z2897,Z2897⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4762 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z5360,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6348,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3073,(R (R Z7228 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z826,(R (R Z4854 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1564 27),Z5476,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,(R (R Z6738 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3274,Z7389,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7607,(R u65 Z116 65)⟩,⟨Z1041,Z5085,Z1041,Z1041⟩,⟨(R u103 (R u101 Z1988 101) 103),Z5772,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6940 u70 70),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z546 91),Z3820,(R (R Z7768 u34 34) u98 98),(R u91 Z546 91)⟩,⟨Z1203,Z5198,Z1203,Z1203⟩,⟨Z2238,(R Z6040 u70 70),Z2238,Z2238⟩,⟨(R u57 Z2917 57),(R Z7030 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z704,(R (R Z4783 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2441,Z6476,Z2441,Z2441⟩,⟨(R u57 Z3106 57),Z7259,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z901,(R (R Z4871 u8 8) u72 72),Z901,Z901⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨Z2630,Z6803,Z2630,Z2630⟩,⟨Z3300,(R (R Z7446 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z181,Z3593,(R (R Z7651 u34 34) u98 98),Z181⟩,⟨Z1099,Z5111,Z1099,Z1099⟩,⟨(R u57 Z2067 57),Z5798,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2841,(R Z6959 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z595,Z3862,Z7811,Z595⟩,⟨Z1234,Z5231,Z1234,Z1234⟩,⟨Z2260,(R Z6088 u70 70),Z2260,Z2260⟩,⟨(R u121 Z2942 121),(R (R Z7129 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z751,(R (R Z4801 u8 8) u72 72),Z751,Z751⟩,⟨(R u94 Z1477 94),Z5415,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2463,(R (R Z6568 u34 34) u98 98),Z2463,Z2463⟩,⟨(R u94 Z3193 94),Z7301,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z934,(R (R Z4887 u8 8) u72 72),Z934,Z934⟩,⟨Z1657,Z5562,Z1657,Z1657⟩,⟨Z2657,(R (R Z6846 u34 34) u98 98),Z2657,Z2657⟩,⟨Z3326,Z7476,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R (R Z7526 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z1005,Z5013,Z1005,Z1005⟩,⟨Z1835,Z5698,Z1835,Z1835⟩,⟨Z2680,(R Z6905 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z437 65),Z3707,(R (R Z7740 u34 34) u98 98),(R u65 Z437 65)⟩,⟨(R Z1144 u70 70),Z5155,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2167 u98 98),Z5841,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2881,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z618,(R (R Z4750 u8 8) u72 72),Z618,Z618⟩,⟨(R u94 Z1345 94),Z5324,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2367,Z6236,Z2367,Z2367⟩,⟨(R u121 Z2981 121),Z7194,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4824 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1542 94),Z5451,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u57 Z2490 57),(R Z6714 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R (R Z7359 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z7576,(R u1 Z43 1)⟩,⟨Z1029,Z5071,Z1029,Z1029⟩,⟨(R Z1868 u98 98),Z5753,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2698,(R Z6926 u70 70),Z2698,Z2698⟩⟩,⟨⟨Z505,Z3756,(R (R Z7756 u34 34) u98 98),Z505⟩,⟨Z1183,Z5180,Z1183,Z1183⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨Z2901,(R Z7017 u70 70),Z2901,Z2901⟩⟩,⟨⟨Z675,(R (R Z4766 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1391 91),Z5375,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u103 Z2413 103),Z6380,(R u103 Z2413 103),(R u103 Z2413 103)⟩,⟨Z3077,Z7233,Z3077,Z3077⟩⟩,⟨⟨Z830,(R (R Z4858 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1571 27),Z5480,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2589,Z6765,Z2589,Z2589⟩,⟨Z3278,Z7405,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,Z7620,(R u65 Z126 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5090,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z5776,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2811,(R Z6944 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z555 91),Z3824,Z7773,(R u91 Z555 91)⟩,⟨Z1210,Z5208,Z1210,Z1210⟩,⟨Z2242,(R Z6050 u70 70),Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z7049,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4789 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1427 91),Z5394,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,(R (R Z6538 u34 34) u98 98),Z2445,Z2445⟩,⟨(R u121 Z3138 121),Z7270,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z913,(R (R Z4875 u8 8) u72 72),Z913,Z913⟩,⟨(R u94 Z1634 94),Z5507,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2645,(R (R Z6819 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3308,(R (R Z7450 u34 34) u98 98),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3614,Z7662,(R Z189 u72 72)⟩,⟨Z1107,Z5128,Z1107,Z1107⟩,⟨(R (R Z2112 u97 97) u109 109),Z5807,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2860,(R Z6964 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z602,Z3873,Z7817,Z602⟩,⟨(R Z1248 u72 72),Z5281,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2265,Z6114,Z2265,Z2265⟩,⟨(R u57 Z2947 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,(R (R Z4805 u8 8) u72 72),Z755,Z755⟩,⟨Z1487,Z5421,Z1487,Z1487⟩,⟨Z2467,Z6612,Z2467,Z2467⟩,⟨(R u94 Z3199 94),Z7312,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4891 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5574,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2661,Z6852,Z2661,Z2661⟩,⟨Z3353,Z7489,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z7532,(R u65 Z21 65)⟩,⟨Z1012,Z5018,Z1012,Z1012⟩,⟨Z1849,Z5703,Z1849,Z1849⟩,⟨Z2685,(R Z6911 u70 70),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z450 65),Z3718,(R (R Z7744 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1158,Z5162,Z1158,Z1158⟩,⟨Z2175,Z5851,Z2175,Z2175⟩,⟨Z2888,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4754 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1377 27),Z5333,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6276,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7199,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z804,(R (R Z4839 u8 8) u72 72),Z804,Z804⟩,⟨(R u94 Z1548 94),Z5465,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6719 u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3266,Z7373,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R (R Z7591 u34 34) u98 98),Z88⟩,⟨Z1033,Z5076,Z1033,Z1033⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5759,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2766,(R Z6931 u70 70),Z2766,Z2766⟩⟩,⟨⟨Z509,Z3778,(R (R Z7760 u34 34) u98 98),Z509⟩,⟨Z1189,Z5185,Z1189,Z1189⟩,⟨Z2230,(R (R Z5992 u34 34) u98 98),Z2230,Z2230⟩,⟨Z2905,(R Z7021 u70 70),Z2905,Z2905⟩⟩,⟨⟨Z682,(R (R Z4774 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1395 27),Z5379,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z6438,Z2418,Z2418⟩,⟨Z3095,(R (R Z7250 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4862 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z5486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u98 98),(R (R Z6783 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3284,Z7417,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3570,(R (R Z7643 u34 34) u98 98),(R Z162 u8 8)⟩,⟨(R Z1089 u69 69),Z5096,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2011,Z5784,Z2011,Z2011⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R (R Z6949 u34 34) u70 70) u98 98),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z565,Z3830,Z7798,Z565⟩,⟨(R Z1224 u8 8),Z5213,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2247,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2247,Z2247⟩,⟨(R u121 Z2934 121),(R (R Z7085 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z726,(R (R Z4793 u8 8) u72 72),Z726,Z726⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2449,(R (R Z6544 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3172,Z7282,Z3172,Z3172⟩⟩,⟨⟨Z924,(R (R Z4879 u8 8) u72 72),Z924,Z924⟩,⟨Z1642,Z5542,Z1642,Z1642⟩,⟨Z2649,Z6826,Z2649,Z2649⟩,⟨Z3312,Z7461,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3642,Z7674,(R Z193 u72 72)⟩,⟨(R Z1119 u30 30),Z5134,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2139 u34 34),Z5812,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2865,(R Z6970 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z606,Z3877,Z7822,Z606⟩,⟨(R Z1252 u72 72),Z5297,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2270,Z6162,Z2270,Z2270⟩,⟨(R u57 Z2951 57),Z7159,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,(R (R Z4809 u8 8) u72 72),Z765,Z765⟩,⟨(R u94 Z1528 94),Z5426,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2474,Z6656,Z2474,Z2474⟩,⟨(R u94 Z3203 94),Z7324,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4895 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 Z1797 103),Z5582,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,Z6862,Z2665,Z2665⟩,⟨Z3373,Z7495,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3462,Z7546,(R u65 Z31 65)⟩,⟨Z1018,Z5026,Z1018,Z1018⟩,⟨Z1854,Z5707,Z1854,Z1854⟩,⟨Z2689,(R Z6917 u70 70),Z2689,Z2689⟩⟩,⟨⟨Z484,Z3742,(R (R Z7748 u34 34) u98 98),Z484⟩,⟨Z1169,Z5170,Z1169,Z1169⟩,⟨Z2205,Z5863,Z2205,Z2205⟩,⟨Z2892,(R Z7003 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4758 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5339,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R (R Z6310 u34 34) u98 98),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7207,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z816,(R (R Z4844 u8 8) u72 72),Z816,Z816⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨Z2563,(R Z6725 u70 70),Z2563,Z2563⟩,⟨Z3270,Z7383,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R (R Z7595 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z1037,Z5080,Z1037,Z1037⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5764,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2792,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R (R Z7764 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨Z2234,(R Z6030 u70 70),Z2234,Z2234⟩,⟨Z2909,(R Z7026 u70 70),Z2909,Z2909⟩⟩,⟨⟨Z698,(R (R Z4779 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1403 27),Z5383,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R Z6454 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3101,(R (R Z7254 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z878,(R (R Z4866 u8 8) u72 72),Z878,Z878⟩,⟨(R u91 Z1592 91),Z5492,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,(R (R Z6796 u34 34) u98 98),Z2616,Z2616⟩,⟨Z3294,Z7429,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3577,(R (R Z7647 u34 34) u98 98),(R Z166 u8 8)⟩,⟨(R (R Z1094 u69 69) u117 117),Z5100,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨(R u103 Z2043 103),Z5789,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6953 u70 70),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z583,Z3858,Z7804,Z583⟩,⟨Z1228,Z5217,Z1228,Z1228⟩,⟨Z2254,(R Z6076 u70 70),Z2254,Z2254⟩,⟨(R u121 Z2938 121),Z7110,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R (R Z4797 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1472 u30 30),Z5409,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R (R Z6556 u34 34) u98 98),Z2454,Z2454⟩,⟨(R Z3183 u30 30),Z7295,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z930,(R (R Z4883 u8 8) u72 72),Z930,Z930⟩,⟨(R u94 Z1648 94),Z5548,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2653,(R (R Z6842 u34 34) u98 98),Z2653,Z2653⟩,⟨Z3316,Z7467,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3649,Z7683,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1125,Z5144,Z1125,Z1125⟩,⟨Z2147,Z5816,Z2147,Z2147⟩,⟨Z2869,(R Z6976 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z610,Z3882,Z7839,Z610⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5308,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2275,Z6182,Z2275,Z2275⟩,⟨(R u121 Z2973 121),(R (R Z7178 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,(R (R Z4814 u8 8) u72 72),Z773,Z773⟩,⟨(R u94 Z1532 94),Z5430,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2478,Z6676,Z2478,Z2478⟩,⟨Z3219,Z7337,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4899 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1815 u97 97),Z5663,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2670,Z2670⟩,⟨Z3382,Z7504,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R (R Z7523 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z1000,Z4922,Z1000,Z1000⟩,⟨Z1826,Z5678,Z1826,Z1826⟩,⟨Z2677,(R Z6902 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z406,Z3692,(R (R Z7737 u34 34) u98 98),Z406⟩,⟨Z1134,Z5152,Z1134,Z1134⟩,⟨(R Z2164 u98 98),Z5828,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2877,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2877,Z2877⟩⟩,⟨⟨Z615,(R (R Z4736 u8 8) u72 72),Z615,Z615⟩,⟨(R Z1329 u30 30),Z5318,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2345,Z6204,Z2345,Z2345⟩,⟨(R u121 Z2978 121),Z7189,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,(R (R Z4821 u8 8) u72 72),Z781,Z781⟩,⟨(R u94 Z1538 94),Z5445,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2486,Z6704,Z2486,Z2486⟩,⟨Z3258,(R (R Z7356 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7572,(R u1 Z38 1)⟩,⟨Z1026,Z5065,Z1026,Z1026⟩,⟨(R Z1865 u98 98),Z5747,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2695,(R Z6923 u70 70),Z2695,Z2695⟩⟩,⟨⟨Z499,Z3753,(R (R Z7753 u34 34) u98 98),Z499⟩,⟨Z1180,Z5176,Z1180,Z1180⟩,⟨Z2222,Z5869,Z2222,Z2222⟩,⟨Z2898,(R Z7014 u70 70),Z2898,Z2898⟩⟩,⟨⟨Z671,(R (R Z4763 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1388 91),Z5361,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6350,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3074,Z7229,Z3074,Z3074⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4855 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),Z5477,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,(R (R Z6754 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3275,Z7390,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7608,(R u65 Z117 65)⟩,⟨Z1042,Z5086,Z1042,Z1042⟩,⟨(R u103 (R u101 Z1995 101) 103),Z5773,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6941 u70 70),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z548 91),Z3821,Z7769,(R u91 Z548 91)⟩,⟨Z1205,Z5204,Z1205,Z1205⟩,⟨Z2239,(R Z6042 u70 70),Z2239,Z2239⟩,⟨(R u57 Z2924 57),(R Z7033 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4784 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1424 91),Z5389,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2442,(R (R Z6534 u34 34) u98 98),Z2442,Z2442⟩,⟨(R u57 Z3112 57),Z7261,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z906,(R (R Z4872 u8 8) u72 72),Z906,Z906⟩,⟨Z1626,Z5504,Z1626,Z1626⟩,⟨Z2641,(R (R Z6808 u34 34) u98 98),Z2641,Z2641⟩,⟨Z3301,(R (R Z7447 u34 34) u98 98),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z182,Z3594,Z7655,Z182⟩,⟨Z1101,Z5112,Z1101,Z1101⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u103 Z2842 103),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u103 Z2842 103),(R u103 Z2842 103)⟩⟩,⟨⟨Z596,Z3864,Z7812,Z596⟩,⟨Z1236,Z5233,Z1236,Z1236⟩,⟨Z2262,(R Z6090 u70 70),Z2262,Z2262⟩,⟨(R u121 Z2943 121),(R (R Z7130 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z752,(R (R Z4802 u8 8) u72 72),Z752,Z752⟩,⟨(R u94 Z1481 94),Z5416,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2464,Z6576,Z2464,Z2464⟩,⟨(R u94 Z3194 94),Z7304,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z935,(R (R Z4888 u8 8) u72 72),Z935,Z935⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨Z2658,(R (R Z6847 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3339,Z7478,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R (R Z7527 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z1008,Z5014,Z1008,Z1008⟩,⟨Z1836,Z5699,Z1836,Z1836⟩,⟨Z2681,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z3708,(R (R Z7741 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R Z2168 u98 98),Z5843,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2884,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2884,Z2884⟩⟩,⟨⟨Z621,(R (R Z4751 u8 8) u72 72),Z621,Z621⟩,⟨Z1347,Z5325,Z1347,Z1347⟩,⟨Z2371,Z6238,Z2371,Z2371⟩,⟨(R u121 Z2982 121),Z7196,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4825 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1544 94),Z5452,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2516 121),(R Z6715 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R (R Z7360 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3509,(R (R Z7588 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1030,Z5072,Z1030,Z1030⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨Z2699,(R Z6927 u70 70),Z2699,Z2699⟩⟩,⟨⟨Z506,Z3757,(R (R Z7757 u34 34) u98 98),Z506⟩,⟨Z1186,Z5181,Z1186,Z1186⟩,⟨Z2227,(R Z5954 u70 70),Z2227,Z2227⟩,⟨Z2902,(R Z7018 u70 70),Z2902,Z2902⟩⟩,⟨⟨Z676,(R (R Z4767 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1392 91),Z5376,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z6390,Z2414,Z2414⟩,⟨Z3089,Z7234,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4859 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1572 27),Z5481,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u98 98),(R (R Z6769 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3281,Z7407,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,Z7622,(R u65 Z129 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5092,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z5779,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2813,(R Z6945 u70 70),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z557 91),Z3825,Z7774,(R u91 Z557 91)⟩,⟨Z1214,Z5209,Z1214,Z1214⟩,⟨Z2243,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2243,Z2243⟩,⟨(R u121 Z2931 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4790 u8 8) u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1428 91),Z5400,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2446,(R (R Z6539 u34 34) u98 98),Z2446,Z2446⟩,⟨(R u121 Z3144 121),Z7271,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z918,(R (R Z4876 u8 8) u72 72),Z918,Z918⟩,⟨(R u94 Z1635 94),Z5508,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2646,Z6821,Z2646,Z2646⟩,⟨Z3309,(R (R Z7451 u34 34) u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3615,Z7663,(R Z190 u72 72)⟩,⟨Z1108,Z5129,Z1108,Z1108⟩,⟨Z2117,Z5808,Z2117,Z2117⟩,⟨Z2861,(R Z6965 u70 70),Z2861,Z2861⟩⟩,⟨⟨Z603,Z3874,Z7818,Z603⟩,⟨Z1249,Z5282,Z1249,Z1249⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R Z7134 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R (R Z4806 u8 8) u72 72),Z758,Z758⟩,⟨Z1493,Z5422,Z1493,Z1493⟩,⟨Z2469,Z6620,Z2469,Z2469⟩,⟨(R u94 Z3200 94),Z7314,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4892 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5577,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2662,Z6856,Z2662,Z2662⟩,⟨Z3357,(R (R Z7491 u34 34) u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,Z7533,(R u65 Z22 65)⟩,⟨Z1013,Z5021,Z1013,Z1013⟩,⟨Z1851,Z5704,Z1851,Z1851⟩,⟨Z2686,(R Z6912 u70 70),Z2686,Z2686⟩⟩,⟨⟨Z455,Z3719,(R (R Z7745 u34 34) u98 98),Z455⟩,⟨Z1164,Z5163,Z1164,Z1164⟩,⟨Z2193,Z5853,Z2193,Z2193⟩,⟨Z2889,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2889,Z2889⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4755 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1378 91),Z5335,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6294,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7200,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z809,(R (R Z4840 u8 8) u72 72),Z809,Z809⟩,⟨(R u94 Z1550 94),Z5466,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2541,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2541,Z2541⟩,⟨Z3267,Z7376,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R (R Z7592 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1034,Z5077,Z1034,Z1034⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5760,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2768,(R Z6932 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z510,Z3780,(R (R Z7761 u34 34) u98 98),Z510⟩,⟨Z1196,Z5187,Z1196,Z1196⟩,⟨Z2231,Z6018,Z2231,Z2231⟩,⟨Z2906,(R Z7022 u70 70),Z2906,Z2906⟩⟩,⟨⟨Z684,(R (R Z4775 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1397 27),Z5380,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2431 u109 109),Z6442,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3096,(R (R Z7251 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4863 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1586 91),Z5487,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z6785,Z2594,Z2594⟩,⟨Z3288,Z7419,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3572,(R (R Z7644 u34 34) u98 98),(R Z163 u8 8)⟩,⟨(R (R Z1091 u69 69) u117 117),Z5097,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z2028,Z5785,Z2028,Z2028⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6950 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z576,Z3833,Z7799,Z576⟩,⟨(R Z1225 u8 8),Z5214,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2248,(R Z6068 u70 70),Z2248,Z2248⟩,⟨(R u121 Z2935 121),(R (R Z7097 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R (R Z4794 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1468 u30 30),Z5404,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2451,(R (R Z6546 u34 34) u98 98),Z2451,Z2451⟩,⟨(R Z3180 u30 30),Z7283,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z925,(R (R Z4880 u8 8) u72 72),Z925,Z925⟩,⟨(R u94 Z1643 94),Z5545,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2650,(R (R Z6839 u34 34) u98 98),Z2650,Z2650⟩,⟨Z3313,Z7463,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3644,Z7675,(R u38 Z267 38)⟩,⟨(R Z1121 u30 30),Z5135,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2140,Z5813,Z2140,Z2140⟩,⟨Z2866,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z607,Z3879,Z7826,Z607⟩,⟨(R Z1253 u72 72),Z5303,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2271,Z6166,Z2271,Z2271⟩,⟨(R u57 Z2952 57),Z7164,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z766,(R (R Z4810 u8 8) u72 72),Z766,Z766⟩,⟨(R u94 Z1529 94),Z5427,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2475,Z6660,Z2475,Z2475⟩,⟨(R u94 Z3204 94),Z7326,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4896 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,⟨Z2666,Z6870,Z2666,Z2666⟩,⟨Z3375,Z7498,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3463,Z7550,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1019,Z5029,Z1019,Z1019⟩,⟨Z1861,Z5708,Z1861,Z1861⟩,⟨Z2690,(R Z6918 u70 70),Z2690,Z2690⟩⟩,⟨⟨Z488,Z3743,(R (R Z7749 u34 34) u98 98),Z488⟩,⟨Z1170,Z5171,Z1170,Z1170⟩,⟨Z2217,Z5864,Z2217,Z2217⟩,⟨Z2893,(R Z7004 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4759 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5353,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z6328,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7217 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z822,(R (R Z4846 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1554 27),Z5472,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2565 u34 34),(R Z6726 u70 70),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3271,Z7384,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z7597,(R u1 Z101 1)⟩,⟨Z1038,Z5081,Z1038,Z1038⟩,⟨(R u103 (R u101 Z1985 101) 103),Z5765,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2794,(R Z6937 u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z531 27),Z3793,(R (R Z7765 u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1200,Z5191,Z1200,Z1200⟩,⟨Z2235,(R Z6034 u70 70),Z2235,Z2235⟩,⟨Z2910,(R Z7027 u70 70),Z2910,Z2910⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4780 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1404 27),Z5385,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R (R Z6456 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3102,(R (R Z7255 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z883,(R (R Z4867 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1596 91),Z5493,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2619,Z6798,Z2619,Z2619⟩,⟨Z3295,Z7430,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3579,(R (R Z7648 u34 34) u98 98),(R Z167 u8 8)⟩,⟨Z1095,Z5101,Z1095,Z1095⟩,⟨(R u103 Z2045 103),Z5792,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2837,(R Z6954 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z590,Z3859,Z7806,Z590⟩,⟨Z1229,Z5218,Z1229,Z1229⟩,⟨Z2256,(R Z6080 u70 70),Z2256,Z2256⟩,⟨(R u121 Z2939 121),Z7113,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z737,(R (R Z4798 u8 8) u72 72),Z737,Z737⟩,⟨Z1473,Z5412,Z1473,Z1473⟩,⟨Z2455,(R (R Z6558 u34 34) u98 98),Z2455,Z2455⟩,⟨(R Z3184 u30 30),(R (R Z7297 u34 34) u98 98),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z931,(R (R Z4884 u8 8) u72 72),Z931,Z931⟩,⟨Z1649,Z5552,Z1649,Z1649⟩,⟨Z2654,(R (R Z6843 u34 34) u98 98),Z2654,Z2654⟩,⟨Z3319,Z7468,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3651,(R (R Z7733 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1126 94),Z5148,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2150,Z5818,Z2150,Z2150⟩,⟨Z2870,(R Z6977 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z611,Z3886,Z7841,Z611⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5309,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,Z6188,Z2329,Z2329⟩,⟨(R u121 Z2974 121),Z7179,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z774,(R (R Z4815 u8 8) u72 72),Z774,Z774⟩,⟨(R u94 Z1533 94),Z5431,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2479,Z6680,Z2479,Z2479⟩,⟨Z3233,Z7338,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4900 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2672,(R Z6892 u70 70),Z2672,Z2672⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R (R Z7524 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z1001,Z4923,Z1001,Z1001⟩,⟨Z1827,Z5679,Z1827,Z1827⟩,⟨Z2678,(R Z6903 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z411 1),Z3694,(R (R Z7738 u34 34) u98 98),(R u1 Z411 1)⟩,⟨(R u94 Z1136 94),Z5153,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2165 u98 98),Z5829,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2878,(R (R (R Z6993 u34 34) u70 70) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z616,(R (R Z4741 u8 8) u72 72),Z616,Z616⟩,⟨(R Z1330 u30 30),Z5320,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2348,Z6216,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R (R Z7192 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z789,(R (R Z4822 u8 8) u72 72),Z789,Z789⟩,⟨(R u94 Z1539 94),Z5446,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2487,Z6706,Z2487,Z2487⟩,⟨Z3259,(R (R Z7357 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7573,(R u1 Z40 1)⟩,⟨Z1027,Z5066,Z1027,Z1027⟩,⟨(R Z1866 u98 98),Z5749,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2696,(R Z6924 u70 70),Z2696,Z2696⟩⟩,⟨⟨Z500,Z3754,(R (R Z7754 u34 34) u98 98),Z500⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨Z2899,(R Z7015 u70 70),Z2899,Z2899⟩⟩,⟨⟨Z672,(R (R Z4764 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1389 91),Z5362,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6356,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3075,Z7230,Z3075,Z3075⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4856 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z5478,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6756,Z2585,Z2585⟩,⟨Z3276,(R (R Z7401 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,Z7609,(R u65 Z118 65)⟩,⟨Z1044,Z5087,Z1044,Z1044⟩,⟨(R u103 (R u101 Z1996 101) 103),Z5774,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R Z2805 u102 102),(R Z6942 u70 70),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3822,Z7771,(R u91 Z550 91)⟩,⟨Z1206,Z5205,Z1206,Z1206⟩,⟨Z2240,(R Z6044 u70 70),Z2240,Z2240⟩,⟨(R u57 Z2926 57),(R Z7035 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4785 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1425 91),Z5390,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,(R (R Z6536 u34 34) u98 98),Z2443,Z2443⟩,⟨(R u57 Z3118 57),Z7267,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z907,(R (R Z4873 u8 8) u72 72),Z907,Z907⟩,⟨(R Z1628 u30 30),Z5505,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2642,Z6810,Z2642,Z2642⟩,⟨Z3302,(R (R Z7448 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z187,Z3596,Z7656,Z187⟩,⟨Z1102,Z5113,Z1102,Z1102⟩,⟨(R u121 Z2100 121),Z5803,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2854 u117 117),(R Z6962 u70 70),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨Z598,Z3866,Z7813,Z598⟩,⟨Z1240,Z5274,Z1240,Z1240⟩,⟨Z2263,(R Z6094 u70 70),Z2263,Z2263⟩,⟨(R u121 Z2945 121),(R (R Z7131 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,(R (R Z4803 u8 8) u72 72),Z753,Z753⟩,⟨(R u94 Z1482 94),Z5417,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2465,Z6580,Z2465,Z2465⟩,⟨Z3196,Z7308,Z3196,Z3196⟩⟩,⟨⟨Z936,(R (R Z4889 u8 8) u72 72),Z936,Z936⟩,⟨Z1773,Z5571,Z1773,Z1773⟩,⟨Z2659,Z6848,Z2659,Z2659⟩,⟨Z3341,Z7480,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3439,(R (R Z7528 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1010,Z5016,Z1010,Z1010⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨Z2683,(R Z6908 u70 70),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z443 65),Z3710,(R (R Z7742 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1151,Z5159,Z1151,Z1151⟩,⟨(R Z2169 u98 98),Z5847,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2886,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2886,Z2886⟩⟩,⟨⟨Z630,(R (R Z4752 u8 8) u72 72),Z630,Z630⟩,⟨(R u94 Z1350 94),Z5326,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6248,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7197,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4828 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1545 94),Z5453,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u121 Z2523 121),(R Z6716 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3264,(R (R Z7361 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R (R Z7589 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1031,Z5073,Z1031,Z1031⟩,⟨(R Z1870 u98 98),Z5757,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2753,(R Z6928 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z507,Z3758,(R (R Z7758 u34 34) u98 98),Z507⟩,⟨Z1187,Z5183,Z1187,Z1187⟩,⟨Z2228,Z5958,Z2228,Z2228⟩,⟨Z2903,(R Z7019 u70 70),Z2903,Z2903⟩⟩,⟨⟨Z678,(R (R Z4768 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1393 91),Z5377,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6398,Z2415,Z2415⟩,⟨Z3090,(R (R Z7248 u34 34) u98 98),Z3090,Z3090⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4860 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5484,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u98 98),Z6775,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3282,(R (R Z7413 u34 34) u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z7623,(R u65 Z130 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5093,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z5780,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2815,(R Z6946 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z558 91),Z3828,Z7784,(R u91 Z558 91)⟩,⟨Z1219,Z5210,Z1219,Z1219⟩,⟨Z2244,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2244,Z2244⟩,⟨(R u121 Z2932 121),(R (R Z7072 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4791 u8 8) u72 72),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1429 91),Z5401,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,(R (R Z6540 u34 34) u98 98),Z2447,Z2447⟩,⟨(R (R Z3155 u109 109) u117 117),Z7279,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z922,(R (R Z4877 u8 8) u72 72),Z922,Z922⟩,⟨(R u94 Z1636 94),Z5528,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2647,Z6823,Z2647,Z2647⟩,⟨Z3310,(R (R Z7452 u34 34) u98 98),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z191,Z3619,Z7667,Z191⟩,⟨Z1111,Z5131,Z1111,Z1111⟩,⟨Z2130,Z5809,Z2130,Z2130⟩,⟨Z2863,(R Z6966 u70 70),Z2863,Z2863⟩⟩,⟨⟨Z604,Z3875,Z7819,Z604⟩,⟨(R Z1250 u72 72),Z5283,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2268,(R (R Z6130 u34 34) u98 98),Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,(R (R Z4807 u8 8) u72 72),Z761,Z761⟩,⟨Z1499,Z5423,Z1499,Z1499⟩,⟨Z2472,Z6624,Z2472,Z2472⟩,⟨Z3201,Z7317,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4893 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5578,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2663,Z6859,Z2663,Z2663⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,Z7536,(R u65 Z25 65)⟩,⟨Z1014,Z5022,Z1014,Z1014⟩,⟨Z1852,Z5705,Z1852,Z1852⟩,⟨Z2687,(R Z6913 u70 70),Z2687,Z2687⟩⟩,⟨⟨Z459,Z3727,(R (R Z7746 u34 34) u98 98),Z459⟩,⟨Z1167,Z5165,Z1167,Z1167⟩,⟨Z2200,Z5854,Z2200,Z2200⟩,⟨Z2890,(R Z7001 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4756 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1379 91),Z5337,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u102 102),Z6298,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7203,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z810,(R (R Z4842 u8 8) u72 72),Z810,Z810⟩,⟨(R u94 Z1551 94),Z5468,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2548,(R Z6722 u70 70),Z2548,Z2548⟩,⟨Z3268,Z7377,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R (R Z7593 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1035,Z5078,Z1035,Z1035⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5761,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2771,(R Z6933 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z511,Z3784,(R (R Z7762 u34 34) u98 98),Z511⟩,⟨Z1197,Z5188,Z1197,Z1197⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨Z2907,(R Z7023 u70 70),Z2907,Z2907⟩⟩,⟨⟨Z686,(R (R Z4776 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1398 27),Z5381,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3099,(R (R Z7252 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4864 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),Z5488,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,Z6789,Z2600,Z2600⟩,⟨Z3289,(R (R Z7424 u34 34) u98 98),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3574,(R (R Z7645 u34 34) u98 98),(R Z164 u8 8)⟩,⟨(R (R Z1092 u69 69) u117 117),Z5098,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨(R (R Z2036 u8 8) u39 39),Z5786,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6951 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z578,Z3837,Z7802,Z578⟩,⟨(R Z1226 u8 8),Z5215,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2251,(R Z6070 u70 70),Z2251,Z2251⟩,⟨(R u121 Z2936 121),Z7099,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z729,(R (R Z4795 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1469 u30 30),Z5405,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2452,(R (R Z6548 u34 34) u98 98),Z2452,Z2452⟩,⟨(R Z3181 u30 30),Z7293,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z927,(R (R Z4881 u8 8) u72 72),Z927,Z927⟩,⟨(R u94 Z1646 94),Z5546,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2651,(R (R Z6840 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3314,Z7464,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3645,Z7678,(R (R Z268 u5 5) u8 8)⟩,⟨Z1122,Z5136,Z1122,Z1122⟩,⟨(R Z2143 u34 34),Z5814,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2867,(R Z6973 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z608,Z3880,Z7834,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5305,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2272,Z6172,Z2272,Z2272⟩,⟨(R u57 Z2954 57),Z7173,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,(R (R Z4811 u8 8) u72 72),Z771,Z771⟩,⟨(R u94 Z1530 94),Z5428,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2476,Z6664,Z2476,Z2476⟩,⟨Z3205,(R (R Z7333 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4897 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1800,Z5584,Z1800,Z1800⟩,⟨Z2667,Z6874,Z2667,Z2667⟩,⟨Z3376,(R (R Z7502 u34 34) u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z7554,Z35⟩,⟨Z1021,Z5033,Z1021,Z1021⟩,⟨Z1862,Z5734,Z1862,Z1862⟩,⟨Z2691,(R Z6919 u70 70),Z2691,Z2691⟩⟩,⟨⟨Z489,Z3745,(R (R Z7750 u34 34) u98 98),Z489⟩,⟨Z1175,Z5172,Z1175,Z1175⟩,⟨Z2219,Z5865,Z2219,Z2219⟩,⟨Z2895,(R Z7005 u70 70),Z2895,Z2895⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4760 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z5354,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z6338,Z2392,Z2392⟩,⟨Z3052,Z7219,Z3052,Z3052⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4847 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5473,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,(R Z6727 u70 70),Z2568,Z2568⟩,⟨Z3272,Z7385,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7599,(R u1 Z104 1)⟩,⟨Z1039,Z5083,Z1039,Z1039⟩,⟨(R u103 (R u101 Z1986 101) 103),Z5769,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6938 u70 70),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z541 91),Z3799,(R (R Z7766 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨Z2236,(R Z6036 u70 70),Z2236,Z2236⟩,⟨Z2911,(R Z7028 u70 70),Z2911,Z2911⟩⟩,⟨⟨Z701,(R (R Z4781 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1421 91),Z5386,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z6468,Z2439,Z2439⟩,⟨Z3103,(R (R Z7256 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z896,(R (R Z4869 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1597 91),Z5494,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,Z6800,Z2621,Z2621⟩,⟨Z3297,(R (R Z7444 u34 34) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z175,Z3589,(R (R Z7649 u34 34) u98 98),Z175⟩,⟨Z1096,Z5104,Z1096,Z1096⟩,⟨Z2054,Z5793,Z2054,Z2054⟩,⟨(R u103 Z2838 103),(R Z6956 u70 70),(R u103 Z2838 103),(R u103 Z2838 103)⟩⟩,⟨⟨Z592,Z3860,Z7807,Z592⟩,⟨Z1231,Z5219,Z1231,Z1231⟩,⟨Z2258,(R Z6084 u70 70),Z2258,Z2258⟩,⟨(R u121 Z2940 121),Z7114,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,(R (R Z4799 u8 8) u72 72),Z739,Z739⟩,⟨(R u94 Z1475 94),Z5413,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2458,(R (R Z6560 u34 34) u98 98),Z2458,Z2458⟩,⟨Z3187,Z7298,Z3187,Z3187⟩⟩,⟨⟨Z932,(R (R Z4885 u8 8) u72 72),Z932,Z932⟩,⟨Z1651,Z5555,Z1651,Z1651⟩,⟨Z2655,(R (R Z6844 u34 34) u98 98),Z2655,Z2655⟩,⟨Z3320,Z7474,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3689,(R (R Z7734 u34 34) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1128,Z5149,Z1128,Z1128⟩,⟨Z2155,Z5819,Z2155,Z2155⟩,⟨Z2873,(R Z6978 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z612,Z3891,Z7847,Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5312,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R (R Z6194 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2975 121),Z7180,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z775,(R (R Z4816 u8 8) u72 72),Z775,Z775⟩,⟨(R u94 Z1534 94),Z5433,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2480,Z6688,Z2480,Z2480⟩,⟨Z3234,(R (R Z7353 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4901 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1823,Z5672,Z1823,Z1823⟩,⟨Z2674,(R Z6896 u70 70),Z2674,Z2674⟩,⟨Z3385,Z7507,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R (R Z7525 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z1002,Z4953,Z1002,Z1002⟩,⟨Z1828,Z5685,Z1828,Z1828⟩,⟨Z2679,(R Z6904 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z434 65),Z3696,(R (R Z7739 u34 34) u98 98),(R u65 Z434 65)⟩,⟨(R u94 Z1139 94),Z5154,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2166,Z5837,Z2166,Z2166⟩,⟨Z2879,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2879,Z2879⟩⟩,⟨⟨Z617,(R (R Z4742 u8 8) u72 72),Z617,Z617⟩,⟨(R u94 Z1344 94),Z5322,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2352 u45 45),Z6222,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z2980 121),Z7193,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,(R (R Z4823 u8 8) u72 72),Z796,Z796⟩,⟨(R u94 Z1540 94),Z5450,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2488,Z6710,Z2488,Z2488⟩,⟨Z3260,(R (R Z7358 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7575,(R u1 Z41 1)⟩,⟨Z1028,Z5069,Z1028,Z1028⟩,⟨(R Z1867 u98 98),Z5751,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2697,(R Z6925 u70 70),Z2697,Z2697⟩⟩,⟨⟨Z501,Z3755,(R (R Z7755 u34 34) u98 98),Z501⟩,⟨Z1182,Z5179,Z1182,Z1182⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨Z2900,(R Z7016 u70 70),Z2900,Z2900⟩⟩,⟨⟨Z673,(R (R Z4765 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1390 91),Z5366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2407 u39 39),(R (R Z6362 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3076,Z7232,Z3076,Z3076⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4857 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),Z5479,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u98 98),Z6760,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3277,Z7403,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,Z7612,(R u65 Z125 65)⟩,⟨Z1053,Z5088,Z1053,Z1053⟩,⟨(R u103 (R u101 Z1997 101) 103),Z5775,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2806,(R Z6943 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3823,Z7772,(R u91 Z554 91)⟩,⟨Z1208,Z5206,Z1208,Z1208⟩,⟨Z2241,(R Z6046 u70 70),Z2241,Z2241⟩,⟨(R u57 Z2929 57),(R (R Z7043 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z710,(R (R Z4787 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1426 91),Z5392,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R (R Z6537 u34 34) u98 98),Z2444,Z2444⟩,⟨(R u121 Z3132 121),Z7268,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z911,(R (R Z4874 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1629 u30 30),Z5506,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2644,Z6815,Z2644,Z2644⟩,⟨Z3303,(R (R Z7449 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3613,Z7661,(R Z188 u72 72)⟩,⟨Z1105,Z5114,Z1105,Z1105⟩,⟨(R u121 Z2106 121),Z5805,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2859,(R Z6963 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z600,Z3868,Z7815,Z600⟩,⟨Z1245,Z5275,Z1245,Z1245⟩,⟨Z2264,(R Z6100 u70 70),Z2264,Z2264⟩,⟨Z2946,(R (R Z7132 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z754,(R (R Z4804 u8 8) u72 72),Z754,Z754⟩,⟨(R u94 Z1483 94),Z5418,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2466,Z6608,Z2466,Z2466⟩,⟨Z3198,(R (R Z7310 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4890 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5572,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2660,Z6849,Z2660,Z2660⟩,⟨Z3351,Z7483,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z7531,(R u65 Z19 65)⟩,⟨Z1011,Z5017,Z1011,Z1011⟩,⟨Z1838,Z5702,Z1838,Z1838⟩,⟨Z2684,(R Z6909 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R (R Z7743 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1152,Z5161,Z1152,Z1152⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨Z2887,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2887,Z2887⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4753 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1357,Z5331,Z1357,Z1357⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z6256 u34 34) u98 98),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7198,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4833 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1547 94),Z5464,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2529 121),(R Z6717 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,Z7362,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R (R Z7590 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z1032,Z5074,Z1032,Z1032⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5758,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2764,(R Z6929 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z508,Z3776,(R (R Z7759 u34 34) u98 98),Z508⟩,⟨Z1188,Z5184,Z1188,Z1188⟩,⟨Z2229,Z5978,Z2229,Z2229⟩,⟨Z2904,(R Z7020 u70 70),Z2904,Z2904⟩⟩,⟨⟨Z680,(R (R Z4769 u8 8) u72 72),Z680,Z680⟩,⟨Z1394,Z5378,Z1394,Z1394⟩,⟨(R u103 Z2417 103),(R (R Z6410 u34 34) u98 98),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3093,(R (R Z7249 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4861 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1584 91),Z5485,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u98 98),Z6779,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,Z7415,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3568,Z7624,Z141⟩,⟨(R (R Z1068 u5 5) u53 53),Z5095,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u103 Z2009 103),Z5783,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2824,(R Z6947 u70 70),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3829,Z7797,Z560⟩,⟨(R Z1222 u8 8),Z5212,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2245,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2245,Z2245⟩,⟨(R u121 Z2933 121),Z7079,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R (R Z4792 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1430 91),Z5402,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,(R (R Z6542 u34 34) u98 98),Z2448,Z2448⟩,⟨Z3158,Z7280,Z3158,Z3158⟩⟩,⟨⟨Z923,(R (R Z4878 u8 8) u72 72),Z923,Z923⟩,⟨Z1640,Z5530,Z1640,Z1640⟩,⟨Z2648,Z6825,Z2648,Z2648⟩,⟨Z3311,Z7453,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3620,Z7673,(R Z192 u72 72)⟩,⟨Z1114,Z5133,Z1114,Z1114⟩,⟨(R Z2138 u34 34),Z5811,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2864,(R Z6968 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z605,Z3876,Z7820,Z605⟩,⟨(R Z1251 u72 72),Z5294,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2269,Z6158,Z2269,Z2269⟩,⟨(R u57 Z2950 57),(R (R Z7136 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,(R (R Z4808 u8 8) u72 72),Z764,Z764⟩,⟨(R u94 Z1527 94),Z5424,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2473,Z6632,Z2473,Z2473⟩,⟨(R u94 Z3202 94),Z7320,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4894 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 Z1796 103),Z5581,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2664,Z6860,Z2664,Z2664⟩,⟨Z3372,Z7493,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,Z7543,(R u65 Z26 65)⟩,⟨Z1016,Z5025,Z1016,Z1016⟩,⟨Z1853,Z5706,Z1853,Z1853⟩,⟨Z2688,(R Z6916 u70 70),Z2688,Z2688⟩⟩,⟨⟨Z481,Z3729,(R (R Z7747 u34 34) u98 98),Z481⟩,⟨Z1168,Z5168,Z1168,Z1168⟩,⟨Z2203,Z5857,Z2203,Z2203⟩,⟨Z2891,(R Z7002 u70 70),Z2891,Z2891⟩⟩,⟨⟨Z656,(R (R Z4757 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1380 91),Z5338,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z6304,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7205 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z813,(R (R Z4843 u8 8) u72 72),Z813,Z813⟩,⟨(R u94 Z1552 94),Z5470,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2554,(R Z6724 u70 70),Z2554,Z2554⟩,⟨Z3269,Z7382,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3522,(R (R Z7594 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z1036,Z5079,Z1036,Z1036⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5763,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2790,(R Z6934 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z512,Z3787,(R (R Z7763 u34 34) u98 98),Z512⟩,⟨Z1198,Z5189,Z1198,Z1198⟩,⟨Z2233,Z6026,Z2233,Z2233⟩,⟨Z2908,(R Z7024 u70 70),Z2908,Z2908⟩⟩,⟨⟨Z689,(R (R Z4777 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1401 27),Z5382,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2436,Z6446,Z2436,Z2436⟩,⟨Z3100,(R (R Z7253 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4865 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1591 91),Z5489,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2606,Z6794,Z2606,Z2606⟩,⟨Z3292,Z7428,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z165,Z3575,(R (R Z7646 u34 34) u98 98),Z165⟩,⟨(R (R Z1093 u69 69) u117 117),Z5099,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R u103 Z2042 103),Z5788,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R Z2831 u39 39),(R Z6952 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z580,Z3854,Z7803,Z580⟩,⟨(R Z1227 u8 8),Z5216,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2253,(R Z6072 u70 70),Z2253,Z2253⟩,⟨(R u121 Z2937 121),(R (R Z7108 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z731,(R (R Z4796 u8 8) u72 72),Z731,Z731⟩,⟨(R Z1470 u30 30),Z5408,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2453,(R (R Z6554 u34 34) u98 98),Z2453,Z2453⟩,⟨(R Z3182 u30 30),Z7294,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z929,(R (R Z4882 u8 8) u72 72),Z929,Z929⟩,⟨(R u94 Z1647 94),Z5547,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2652,(R (R Z6841 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3315,Z7466,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z7679,Z300⟩,⟨(R u94 Z1123 94),Z5137,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2144,Z5815,Z2144,Z2144⟩,⟨Z2868,(R Z6975 u70 70),Z2868,Z2868⟩⟩,⟨⟨Z609,Z3881,Z7836,Z609⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5307,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2274,Z6176,Z2274,Z2274⟩,⟨(R u57 Z2955 57),Z7175,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,(R (R Z4812 u8 8) u72 72),Z772,Z772⟩,⟨(R u94 Z1531 94),Z5429,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2477,Z6672,Z2477,Z2477⟩,⟨Z3211,Z7335,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4898 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z5586,Z1801,Z1801⟩,⟨Z2668,Z6878,Z2668,Z2668⟩,⟨Z3378,Z7503,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3470,(R (R Z7568 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1022,Z5039,Z1022,Z1022⟩,⟨Z1863,Z5735,Z1863,Z1863⟩,⟨Z2692,(R Z6920 u70 70),Z2692,Z2692⟩⟩,⟨⟨Z491,Z3750,(R (R Z7751 u34 34) u98 98),Z491⟩,⟨Z1176,Z5174,Z1176,Z1176⟩,⟨Z2220,Z5866,Z2220,Z2220⟩,⟨Z2896,(R Z7008 u70 70),Z2896,Z2896⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4761 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z5359,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3069,Z7222,Z3069,Z3069⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4852 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),Z5474,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R Z6730 u70 70),Z2574,Z2574⟩,⟨Z3273,Z7387,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7602,(R u65 Z115 65)⟩,⟨Z1040,Z5084,Z1040,Z1040⟩,⟨(R u103 (R u101 Z1987 101) 103),Z5771,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z6939 u70 70),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z3818,(R (R Z7767 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1202,Z5193,Z1202,Z1202⟩,⟨Z2237,(R Z6038 u70 70),Z2237,Z2237⟩,⟨(R u57 Z2915 57),(R Z7029 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4782 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2440,Z6472,Z2440,Z2440⟩,⟨Z3105,Z7257,Z3105,Z3105⟩⟩,⟨⟨Z898,(R (R Z4870 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1598 91),Z5500,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,Z6801,Z2627,Z2627⟩,⟨Z3299,(R (R Z7445 u34 34) u98 98),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z176,Z3591,(R (R Z7650 u34 34) u98 98),Z176⟩,⟨Z1098,Z5108,Z1098,Z1098⟩,⟨(R (R Z2063 u72 72) u102 102),Z5796,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2839,(R Z6958 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z593,Z3861,Z7808,Z593⟩,⟨Z1232,Z5221,Z1232,Z1232⟩,⟨Z2259,(R Z6086 u70 70),Z2259,Z2259⟩,⟨(R u121 Z2941 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z747,(R (R Z4800 u8 8) u72 72),Z747,Z747⟩,⟨(R u94 Z1476 94),Z5414,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2462,(R (R Z6562 u34 34) u98 98),Z2462,Z2462⟩,⟨Z3192,Z7300,Z3192,Z3192⟩⟩,⟨⟨Z933,(R (R Z4886 u8 8) u72 72),Z933,Z933⟩,⟨Z1652,Z5556,Z1652,Z1652⟩,⟨Z2656,(R (R Z6845 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3325,Z7475,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3690,(R (R Z7735 u34 34) u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨(R u94 Z1130 94),Z5150,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2156,Z5820,Z2156,Z2156⟩,⟨Z2874,(R Z6979 u70 70),Z2874,Z2874⟩⟩,⟨⟨Z613,(R (R Z4733 u8 8) u72 72),Z613,Z613⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5315,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z6196 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2976 121),Z7182,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z776,(R (R Z4817 u8 8) u72 72),Z776,Z776⟩,⟨(R u94 Z1536 94),Z5436,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2481,Z6690,Z2481,Z2481⟩,⟨Z3239,(R (R Z7354 u34 34) u98 98),Z3239,Z3239⟩⟩,⟨⟨Z985,(R (R Z4902 u8 8) u72 72),Z985,Z985⟩,⟨Z1824,Z5676,Z1824,Z1824⟩,⟨Z2675,(R Z6900 u70 70),Z2675,Z2675⟩,⟨Z3386,Z7509,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32261 ok32261)
