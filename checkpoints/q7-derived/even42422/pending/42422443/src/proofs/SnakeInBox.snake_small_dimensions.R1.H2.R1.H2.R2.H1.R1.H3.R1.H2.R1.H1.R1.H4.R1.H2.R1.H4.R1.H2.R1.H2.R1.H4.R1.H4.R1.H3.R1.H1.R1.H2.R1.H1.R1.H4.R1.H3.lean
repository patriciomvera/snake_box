import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s38541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 9445471634152094990350) (lf 57349)) (node (lf 6912548903) (lf 6346436652957855711262) (lf 1153035864554602528) (lf 6912548903)) (node (lf 12953575583) (lf 9371900862525073948744) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 6272613635771236352008) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 148436083138566) (lf 3227993) (lf 990876590349172756) (lf 148436083138566)) (node (lf 130304007577771) (lf 8264952085320225423400) (lf 936845490925207594) (lf 130304007577771)) (node (lf 128106595147913) (lf 135799216635918) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144046262788341934) (lf 129757137141768) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 119307280490633) (lf 95668115193886) (lf 1071977667526246420) (lf 119307280490633)) (node (lf 106114751783081) (lf 8264979109117012951084) (lf 1153042462698111024) (lf 106114751783081)) (node (lf 48934106603593) (lf 972875936540852256) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 765702106002047012) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8781623041275036631066) (lf 8191075032088930599054)) (node (lf 12953526441) (lf 7379562419573154644020) (lf 1153040265822339160) (lf 12953526441)) (node (lf 53332690018337) (lf 1071984266676387944) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841377) (lf 127558113919080) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8191147080333092323342) (lf 2483101701)) (node (lf 31338833158153) (lf 6862999530218191224862) (lf 1153051257717391392) (lf 31338833158153)) (node (lf 96718788228421268288241696) (lf 9371981927318366765128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500509225) (lf 7969732104954111623176) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 3178857) (lf 7969732111551181389844) (lf 14161240211)) (node (lf 130304812884109) (lf 7896107275837910876200) (lf 1071971071932874794) (lf 130304812884109)) (node (lf 1630351) (lf 118756651761715) (lf 1630351) (lf 1630351)) (node (lf 132507057856689) (lf 972855594233561102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270046982769172498) (lf 125355600674856) (lf 1062937483324686362) (lf 1270046982769172498)) (node (lf 1482931) (lf 9150611975841031946284) (lf 999913479102775356) (lf 1482931)) (node (lf 53332287234073) (lf 1153019921904435236) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854497302812360888) (lf 972870987396349994) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 106113677910169) (lf 131956697071716) (lf 990882088712699936) (lf 106113677910169)) (node (lf 103916399583387) (lf 9298167918430513791028) (lf 129757137797208) (lf 103916399583387)) (node (lf 141302345474257) (lf 972854494453497864) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926084087873) (lf 6051198666989325418510) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 990900779202691086) (lf 1543626759)) (node (lf 101716705222793) (lf 9371846796239801221150) (lf 1062952877158793252) (lf 101716705222793)) (node (lf 9445602264933327044768) (lf 9372081019704308629600) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 8191147077034557440008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295670933) (lf 3408249) (lf 7969786154746709934100) (lf 14295670933)) (node (lf 97318524510351) (lf 9298167911833444024360) (lf 7305757426680649449520) (lf 97318524510351)) (node (lf 117661972979858) (lf 806241099852414990) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056437) (lf 120956212314132) (lf 2056437) (lf 2056437))) (node (node (lf 14832378005) (lf 102266258800686) (lf 990885386844979226) (lf 14832378005)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 8781650081564498575420) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 999897535378866224) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224768221) (lf 1153018271026380848) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15235113123) (lf 7084306412609045069848) (lf 6936768493214165762080) (lf 15235113123)) (node (lf 35738221977645) (lf 9298122885732774887482) (lf 1071986469256413288) (lf 35738221977645)) (node (lf 1876069) (lf 7969633025762309292040) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700960) (lf 6493947546356924235790) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9740205143286557491204) (lf 3178821) (lf 9445705821332718682126) (lf 9740205143286557491204)) (node (lf 1342104577746755618) (lf 9297933724652820332584) (lf 1153035864823037988) (lf 1342104577746755618)) (node (lf 1646665) (lf 806229004821676040) (lf 1646665) (lf 1646665)) (node (lf 138554573168812) (lf 8560181037701221892104) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1253401) (lf 92369177608216) (lf 972891878654148628) (lf 1253401)) (node (lf 35737416622121) (lf 7379481350381815316524) (lf 120960239140912) (lf 35737416622121)) (node (lf 52232641372183) (lf 120958292754452) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 129752707989530) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 131953475846196) (lf 9445579727140221845530) (lf 18144022454287)) (node (lf 2023591) (lf 8486529190285791756334) (lf 1062968272603512902) (lf 2023591)) (node (lf 53332690001951) (lf 14765654135) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 1071965572361470022) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229436579) (lf 7822230218754297856024) (lf 8781496943784004911136) (lf 125906229436579)) (node (lf 12953559221) (lf 9298185939426093072448) (lf 12953559221) (lf 12953559221)) (node (lf 1099008066820260004) (lf 8191020976244990836744) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 8191075022739054264334) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 936842190511226894) (lf 286727)) (node (lf 11745419427) (lf 6420241643651337650206) (lf 1062968270053376032) (lf 11745419427)) (node (lf 17114325179) (lf 9371909869724328706120) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755017) (lf 936836692550352904) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745353871) (lf 3211615) (lf 936836693355659284) (lf 11745353871)) (node (lf 103915460059277) (lf 7084387486198430908456) (lf 1062946280491581482) (lf 103915460059277)) (node (lf 128107668906121) (lf 98417029251104) (lf 128107668906121) (lf 128107668906121)) (node (lf 70926084202545) (lf 1062971566977695752) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119309428007049) (lf 116558836432926) (lf 1071986463619268628) (lf 119309428007049)) (node (lf 132503030833321) (lf 8265006130714777223212) (lf 1062977067220271152) (lf 132503030833321)) (node (lf 66526963769431) (lf 806237802793877540) (lf 66526963769431) (lf 66526963769431)) (node (lf 974935) (lf 114360216289316) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 126457259802696) (lf 1071977667928899610) (lf 8191210140077751713934)) (node (lf 16711622825) (lf 8855301945472603127860) (lf 130856649359470) (lf 16711622825)) (node (lf 123710025212121) (lf 140753327513728) (lf 123710025212121) (lf 123710025212121)) (node (lf 70927023808577) (lf 1044957168736731230) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 303109) (lf 3522857) (lf 9445525677347623534606) (lf 303109)) (node (lf 57727649128457) (lf 9371756724247253647390) (lf 8781415881189735350308) (lf 57727649128457)) (node (lf 141300197744801) (lf 9372081006510169096264) (lf 141300197744801) (lf 141300197744801)) (node (lf 108807751488355205487591464) (lf 8781388844198808289288) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46732801155093) (lf 3162479) (lf 1062939681945321492) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 8855337967672552390696) (lf 1062968270724464682) (lf 8707709976289488437388)) (node (lf 1071978771065127054) (lf 16577691788) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419314385) (lf 129751902683150) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 102265185853586) (lf 138549740404776) (lf 6936714446720102334490) (lf 102265185853586)) (node (lf 1482805) (lf 7084360467899201519662) (lf 990910677894496316) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 114361223168042) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056315) (lf 129753781731370) (lf 2056315) (lf 2056315))) (node (node (lf 15101075617) (lf 139653412798566) (lf 8781388857392947822624) (lf 15101075617)) (node (lf 138001260044443) (lf 9298239976024551850036) (lf 8781695132953935151192) (lf 138001260044443)) (node (lf 123709622460577) (lf 129751768432648) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304359002305) (lf 7305577264003856629774) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 972891878251495438) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 9298167906335885885470) (lf 7969885242734605287460) (lf 6789194545579406164104)) (node (lf 827477) (lf 9372026978707803340900) (lf 827477) (lf 827477)) (node (lf 132506789159081) (lf 7305757404690416893960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5838675991) (lf 3187075) (lf 1062946279015186452) (lf 5838675991)) (node (lf 105015240155279) (lf 9150611973642008690728) (lf 8191201142220318539824) (lf 105015240155279)) (node (lf 7852433429) (lf 129754385727502) (lf 7852433429) (lf 7852433429)) (node (lf 2056439) (lf 1071938084570775572) (lf 2056439) (lf 2056439))) (node (node (lf 12684796045) (lf 117659421818926) (lf 8781415875692177211418) (lf 12684796045)) (node (lf 1515699) (lf 9298023799943902789678) (lf 1071986466303623228) (lf 1515699)) (node (lf 9150593986187843240136) (lf 972880885618245692) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141304224653533) (lf 120958896668732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528088969251) (lf 9150341748868272947224) (lf 990888685782564896) (lf 55528088969251)) (node (lf 11658630518499585720364) (lf 8486403099391829803072) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 13134604255219359170596) (lf 1062927586511929352) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 9482770504547611443392) (lf 990876589946519566) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740205152083657170948) (lf 3293509) (lf 1071977667123593230) (lf 9740205152083657170948)) (node (lf 837765199746654370) (lf 7084333443002902364200) (lf 8781623046772594769956) (lf 837765199746654370)) (node (lf 57730333745223) (lf 806241099449761800) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574823) (lf 999913475613114376) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48930482233365) (lf 105563317338136) (lf 129756331933716) (lf 48930482233365)) (node (lf 62125695672361) (lf 8486285994806401679404) (lf 1071971072335527984) (lf 62125695672361)) (node (lf 122610110882003) (lf 135805524934676) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 765699906978791456) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 131953878499386) (lf 1062958374045925402) (lf 34636831121423)) (node (lf 4362543157) (lf 9150620984139798331438) (lf 129757137649734) (lf 4362543157)) (node (lf 1576312652513853470) (lf 135805256990824) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358887615) (lf 122059750473822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229469349) (lf 7822320290746845429784) (lf 990900780410650656) (lf 125906229469349)) (node (lf 16980123837) (lf 9371981922920320254016) (lf 16980123837) (lf 16980123837)) (node (lf 61029808365639) (lf 9445399573259522048008) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211535) (lf 9445453619753585475598) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1062942980077600782) (lf 1204357)) (node (lf 15503515783) (lf 8412490003615593103390) (lf 129757137338400) (lf 15503515783)) (node (lf 9371810785588751483038) (lf 9150593976835685220424) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129454227529) (lf 8560009900915381501960) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812111379) (lf 3318163) (lf 8560009907512451268628) (lf 1812111379)) (node (lf 97318390243469) (lf 7379562412976084877352) (lf 936857585553293354) (lf 97318390243469)) (node (lf 1044953874296258696) (lf 98418102992944) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192107217) (lf 666610819571810318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 139648580960286) (lf 6493974574551758274586) (lf 7969822186296669536392)) (node (lf 8855301943827497320616) (lf 9371810775139363586092) (lf 1153051258791133232) (lf 8855301943827497320616)) (node (lf 66526426882073) (lf 114360215560228) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023639) (lf 1044925282899525668) (lf 2023639) (lf 2023639))) (node (node (lf 1297071879269629976) (lf 139651399532616) (lf 9445777885523826507802) (lf 1297071879269629976)) (node (lf 34638710399019) (lf 7896107282434980642868) (lf 1071978771064406110) (lf 34638710399019)) (node (lf 123710025179345) (lf 693631317556019208) (lf 123710025179345) (lf 123710025179345)) (node (lf 70926889590897) (lf 129757942481000) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 990895281644470286) (lf 10000375941)) (node (lf 97318121824393) (lf 8265006123018195828766) (lf 990888686051000356) (lf 97318121824393)) (node (lf 141300197728417) (lf 9150611997831264501844) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 990885385637019656) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 936842190913880084) (lf 10182981059645083369476)) (node (lf 61026184060967) (lf 8265096200508301541416) (lf 129757137420330) (lf 61026184060967)) (node (lf 132506252353737) (lf 135805256433768) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 720657313635237908) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832378011) (lf 102266124582956) (lf 990882088310046746) (lf 14832378011)) (node (lf 93091568025198314593337364) (lf 9150395804158429397038) (lf 8781623059966734303292) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 1044933531249999914) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980598971) (lf 891809492638416944) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885984291) (lf 138555109113976) (lf 936842191719186464) (lf 2885984291)) (node (lf 9224218816401005428890) (lf 7896071256936496496698) (lf 129757272047710) (lf 9224218816401005428890)) (node (lf 8302034753247350751392) (lf 5682236760618164142088) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224751857) (lf 8191020979543525720078) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134610055) (lf 3195197) (lf 129756331884558) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 6420241649148895789096) (lf 1062958374717014052) (lf 8560118009301034123400)) (node (lf 1468229559387750471) (lf 9298276037806919712880) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9150666052579047833768) (lf 8191201120230085984264) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268893319) (lf 3441021) (lf 7969840197942238478356) (lf 10268893319)) (node (lf 131403384971407) (lf 9298194933431208296488) (lf 9445579739234849751088) (lf 131403384971407)) (node (lf 134705007239381) (lf 806232304161914900) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056419) (lf 765696608443908122) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 131953073193006) (lf 8191147086930162090010) (lf 846764701211852940)) (node (lf 2023609) (lf 8486403089496225153070) (lf 120960239321158) (lf 2023609)) (node (lf 9150593986187708924056) (lf 999907980940656710) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104127525053) (lf 1071960074803331132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 6862963498122637312024) (lf 8781442900588476366880) (lf 55528894341157)) (node (lf 11658900736126696718380) (lf 9371846814931498893376) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 134706081112293) (lf 6051198663690790535176) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227907) (lf 6051252710184853962766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900803497552822404) (lf 3260743) (lf 8781695092272004923406) (lf 900803497552822404)) (node (lf 102266259726498) (lf 8412499016312405999656) (lf 1071977668599988260) (lf 102266259726498)) (node (lf 5973286921) (lf 972875934930239496) (lf 5973286921) (lf 5973286921)) (node (lf 1648386740367253606) (lf 1153035862943989768) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 84628054252196339615170568) (lf 125354526933016) (lf 8191327227616722354196) (lf 84628054252196339615170568)) (node (lf 91882494649641645491191848) (lf 6862999537914772619308) (lf 8560262124484747264048) (lf 91882494649641645491191848)) (node (lf 122609976631495) (lf 114361223036954) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 114359947853856) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326811) (lf 117660629778496) (lf 1044949473094860826) (lf 122606352326811)) (node (lf 4362543145) (lf 9298276001523035996206) (lf 1062977068696666182) (lf 4362543145)) (node (lf 15101321431) (lf 140751448465536) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 140751448146048) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 7896161310237346398232) (lf 8781541979780278698016) (lf 125906229436549)) (node (lf 8523358271) (lf 9298276011418640646208) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394278) (lf 6936669400828223897608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326223) (lf 7305649321597894688782) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 7305703364793423233038) (lf 1335443)) (node (lf 22542605918217) (lf 7084333437505344225310) (lf 1062971568588308512) (lf 22542605918217)) (node (lf 70922862567473) (lf 8855464086054305038408) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731139051561) (lf 6493992579054663139336) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 3309923) (lf 6493992585651732906004) (lf 10403094675)) (node (lf 130304007577741) (lf 9150449844055423057960) (lf 972891880130543658) (lf 130304007577741)) (node (lf 1958097) (lf 13959790643) (lf 1958097) (lf 1958097)) (node (lf 141303419363537) (lf 765690011374141454) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1270046982769172498) (lf 102265856147496) (lf 7969714100451206758426) (lf 1270046982769172498)) (node (lf 1080969475564863656) (lf 8855446056262632734764) (lf 8191246184813662093372) (lf 1080969475564863656)) (node (lf 66526426865737) (lf 120958292885540) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 792727002301202474) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756967207516225560) (lf 131956428636256) (lf 6493992592248802672672) (lf 10625756967207516225560)) (node (lf 67624059232283) (lf 9371846808334429126708) (lf 140753327751296) (lf 67624059232283)) (node (lf 141302345490593) (lf 792710509358350344) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 140753327194240) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 8781496933888400261134) (lf 1006706695)) (node (lf 128104984289445) (lf 8265042151815214858270) (lf 7305757420083579682852) (lf 128104984289445)) (node (lf 7121298999747529801888) (lf 8855473106447699329120) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803301) (lf 7305703361494888349704) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136283283) (lf 3359091) (lf 8781415872393642328084) (lf 117110136283283)) (node (lf 61026049810447) (lf 9150548923247225389096) (lf 1062977066817617962) (lf 61026049810447)) (node (lf 1522263958689046546) (lf 140749501988992) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9445818464106941382832) (lf 846758103201841172) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832328845) (lf 126455380754476) (lf 8781388854094412939290) (lf 14832328845)) (node (lf 103915996881045) (lf 9150422825756193669166) (lf 129757137567804) (lf 103915996881045)) (node (lf 136904298930389) (lf 891811144321777712) (lf 136904298930389) (lf 136904298930389)) (node (lf 70926889607229) (lf 999895883695505456) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 11208532131) (lf 6862900447727854010392) (lf 8560054950105794822176) (lf 11208532131)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 130857723199598) (lf 68723839311931)) (node (lf 15504023779) (lf 6493893499862860808200) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 9445399576558056931342) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8191327224318187470862) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 7379472340983537303592) (lf 999913477492162596) (lf 32438747504683)) (node (lf 14430052551) (lf 98415687041032) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091565) (lf 9445579717244617195528) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546503) (lf 3506559) (lf 9445579723841686962196) (lf 10671546503)) (node (lf 8781505959783715651726) (lf 9298275998224501112872) (lf 8560181059691454447664) (lf 8781505959783715651726)) (node (lf 1098999269653364884) (lf 846775146168942612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859763) (lf 972862191303327770) (lf 1859763) (lf 1859763))) (node (node (lf 990895282450497676) (lf 102266661453876) (lf 9445525683944693301274) (lf 990895282450497676)) (node (lf 1564839) (lf 8486466139891008454702) (lf 1071971073811923014) (lf 1564839)) (node (lf 16980353237) (lf 1153030368271532102) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 120959567757382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 9297933715856727310360) (lf 7969840204539308245024) (lf 88255274414894044026257412)) (node (lf 12685107381) (lf 8855446067257749012544) (lf 12685107381) (lf 12685107381)) (node (lf 1099008067021611234) (lf 7305577260705321746440) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 7305631307199385174030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 5903651739295679725588) (lf 900812294652502148)) (node (lf 33538124898341) (lf 9371729708147047514152) (lf 1071986464693010468) (lf 33538124898341)) (node (lf 128107132035271) (lf 129754385678344) (lf 128107132035271) (lf 128107132035271)) (node (lf 1648386740300070958) (lf 1062968268442763272) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 119307817394327) (lf 138548666662936) (lf 9445705824631253565460) (lf 119307817394327)) (node (lf 11216124835161333661736) (lf 9150395803058917769260) (lf 999920075367235632) (lf 11216124835161333661736)) (node (lf 9076798002144061472918) (lf 806241101060374560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 1044923083876270112) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 131954281152576) (lf 990910675612794906) (lf 122608365609119)) (node (lf 12953526453) (lf 8264979113515059462196) (lf 999917878491463768) (lf 12953526453)) (node (lf 17114587295) (lf 15839494323) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 129756868739160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 8265105198911463276568) (lf 999913477223727136) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 8265096218100487585864) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 8191047997842755108872) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 8191093037137563779086) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 6494019603950962294798) (lf 155653)) (node (lf 6912598055) (lf 6420223629252828135454) (lf 990910676015448096) (lf 6912598055)) (node (lf 17114341567) (lf 8265105225299742343240) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 6493974564656153624584) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 148437156880390) (lf 3277145) (lf 6051252713483388846100) (lf 148437156880390)) (node (lf 103915460059301) (lf 8412526037910170271784) (lf 7969786166841337839658) (lf 103915460059301)) (node (lf 128107668971721) (lf 98416223944724) (lf 128107668971721) (lf 128107668971721)) (node (lf 1974385) (lf 1071977666720940040) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 98966650126366) (lf 1153042460819062804) (lf 101715631349897)) (node (lf 132503030849705) (lf 8855274919476792344620) (lf 8560289146082511536176) (lf 132503030849705)) (node (lf 66526426882133) (lf 129754385874976) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 792723703766319140) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 117661166649416) (lf 999920073890840602) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 8265006135112823734324) (lf 122060556337246) (lf 12953526425)) (node (lf 70925010329633) (lf 1153049059969204328) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 15839494284) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 73733) (lf 3326245) (lf 8560081961807954444302) (lf 73733)) (node (lf 57728185999397) (lf 7084360459103108497438) (lf 7305676355290286866468) (lf 57728185999397)) (node (lf 106115691421873) (lf 9150666034429723279432) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751488355205487820872) (lf 990882087102087176) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1220629) (lf 3211625) (lf 990882087907393556) (lf 1220629)) (node (lf 6936768500368374268044) (lf 8265042157312772997160) (lf 1153035865225691178) (lf 6936768500368374268044)) (node (lf 1958111) (lf 118759269433432) (lf 1958111) (lf 1958111)) (node (lf 141303419347153) (lf 120955809660942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550660251) (lf 126455112319016) (lf 8781370839695903424538) (lf 12550660251)) (node (lf 1532083) (lf 9150620983040286703660) (lf 129756332261436) (lf 1532083)) (node (lf 66526963769369) (lf 806241101731463210) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812229816) (lf 120957688709162) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 123708011454623) (lf 139653278580836) (lf 8191093047033168429088) (lf 123708011454623)) (node (lf 138001394393259) (lf 9371954894725486215220) (lf 1071977672089649240) (lf 138001394393259)) (node (lf 123709890896033) (lf 120955675410440) (lf 123709890896033) (lf 123709890896033)) (node (lf 116061638510497148122693696) (lf 6272559595874242691086) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 1062958373240619022) (lf 4764852231)) (node (lf 128105521225897) (lf 8486511167091189219358) (lf 8781496945983028166692) (lf 128105521225897)) (node (lf 9445602263833815416992) (lf 8855473108646722584676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474212521) (lf 8560081958509419560968) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 990888684977258516) (lf 7822230218758660702340)) (node (lf 131403519221931) (lf 9371954888128416448552) (lf 936852088397725744) (lf 131403519221931)) (node (lf 1744981) (lf 846775145766289422) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 999880490532716564) (lf 2007267) (lf 2007267))) (node (node (lf 12684894349) (lf 105564793733166) (lf 8191120065332397817882) (lf 12684894349)) (node (lf 9002839869819446395028) (lf 8412580084404233699374) (lf 9445732868219250393148) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 1044933531652653104) (lf 123709622395033) (lf 123709622395033)) (node (lf 139105067180253) (lf 891816089708183612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1351717) (lf 7822176175558769311768) (lf 7305703374689027883040) (lf 1351717)) (node (lf 68723839311925) (lf 9298194943326812946490) (lf 1153051262549229672) (lf 68723839311925)) (node (lf 6778806309) (lf 990869992474001416) (lf 6778806309) (lf 6778806309)) (node (lf 9482770506747171700928) (lf 6936669404126758780942) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9740205152082650513412) (lf 3195205) (lf 999920073085534222) (lf 9740205152082650513412)) (node (lf 1342104577880973346) (lf 9371720700947792756776) (lf 990910676283883556) (lf 1342104577880973346)) (node (lf 5973286983) (lf 806232303356608520) (lf 5973286983) (lf 5973286983)) (node (lf 138554371768492) (lf 1062958372837965832) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 18143619768341) (lf 94568200896536) (lf 120960238911508) (lf 18143619768341)) (node (lf 62125695688745) (lf 7822203208151649861676) (lf 999913478297468976) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 999897533499818004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 1071941383105658906) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121435) (lf 138550545711156) (lf 936857584479551514) (lf 34636831121435)) (node (lf 2023575) (lf 9150611976940543574062) (lf 8781623065464292442182) (lf 2023575)) (node (lf 69825498701855) (lf 16577691856) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 1153030365654286406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 7822257240352062128152) (lf 9445579730438756728864) (lf 99517413531813)) (node (lf 139101174472885) (lf 9371972915721065496640) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008067021611172) (lf 8559955857719852957704) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293449) (lf 8560009904213916385294) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 990885386039672846) (lf 286739)) (node (lf 15503515811) (lf 6641602572536254922782) (lf 8781623044573571514400) (lf 15503515811)) (node (lf 12819226783) (lf 8412724213885960978504) (lf 12819226783) (lf 12819226783)) (node (lf 66527500754985) (lf 7969714090555602108424) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95668115988614) (lf 3244383) (lf 7969714097152671875092) (lf 95668115988614)) (node (lf 130304812884139) (lf 8412553059507934543912) (lf 936852087995072554) (lf 130304812884139)) (node (lf 1044953874766045382) (lf 98417297686564) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 70926084153393) (lf 1062977064535916552) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6789122479188201341064) (lf 117658348077086) (lf 1153051256912085012) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 8486367059599694495788) (lf 8781695110963702595632) (lf 132504104607917)) (node (lf 53332287348761) (lf 806241101328810020) (lf 53332287348761) (lf 53332287348761)) (node (lf 2040055) (lf 972867688861466660) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 131954818023496) (lf 1062971568185655322) (lf 1318945)) (node (lf 16711622809) (lf 9150449850652492824628) (lf 140752254009472) (lf 16711622809)) (node (lf 123710025212113) (lf 1153052358504087662) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023743073) (lf 129757271392350) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 7305757407988951777294) (lf 9463472261)) (node (lf 89464347826477860678582308) (lf 7084387480700872769566) (lf 6936768495413189017636) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 8265105231896812109908) (lf 106115557171377) (lf 106115557171377)) (node (lf 108807751488355205353373736) (lf 9445471630853560107016) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182836929063844724740) (lf 3211631) (lf 8781388850795878055956) (lf 10182836929063844724740)) (node (lf 1433647) (lf 9150485872852442087464) (lf 8781623050071129653290) (lf 1433647)) (node (lf 15101206729) (lf 122057804316766) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314353) (lf 1071934786035892238) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805797013) (lf 139649252048936) (lf 7305649328194964455450) (lf 10805797013)) (node (lf 33538661720085) (lf 7822230230848925761582) (lf 8191327249606954909756) (lf 33538661720085)) (node (lf 103972048137830297449857048) (lf 114360618770474) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523849851) (lf 1071950179198681130) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 136355548954736) (lf 9445471644047699640352) (lf 123708011454617)) (node (lf 7010609527555859234970) (lf 9372026952319524274228) (lf 1071986468182671448) (lf 7010609527555859234970)) (node (lf 141302345441441) (lf 1071933686255829000) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358969585) (lf 936830095883141134) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 120960238862350) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 9371954882630858309662) (lf 990900780679086116) (lf 8560118009301034123428)) (node (lf 1459221260487163908) (lf 9372063007504822370404) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 136904835670185) (lf 936852085713371144) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 8781442893991406600212) (lf 84023517438318590189256710)) (node (lf 131404458762415) (lf 9371972902526925963304) (lf 8560136023695180660784) (lf 131404458762415)) (node (lf 121510599237843) (lf 1071955127135223822) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023651) (lf 1153002877863591956) (lf 2023651) (lf 2023651))) (node (node (lf 14832279693) (lf 123156980039726) (lf 936845489851465754) (lf 14832279693)) (node (lf 1564857) (lf 7822320302841473335342) (lf 1153051259596439612) (lf 1564857)) (node (lf 8265118743802991411352) (lf 1044938479656304700) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304224653501) (lf 999902480765272124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 29140078370853) (lf 9371702677753190219800) (lf 8191147090228696973344) (lf 29140078370853)) (node (lf 11658900736126696767540) (lf 8855337980866691924032) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 130307766132963) (lf 8781289765007005958152) (lf 130307766132963) (lf 130307766132963)) (node (lf 9482761497348356702400) (lf 8559982882616152113166) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110512261111943) (lf 3162439) (lf 1153042460416409614) (lf 110512261111943)) (node (lf 95669055742114) (lf 7379481348182792060968) (lf 999920074561929252) (lf 95669055742114)) (node (lf 48933166964745) (lf 846775145363636232) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 1044949471886901256) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 109961363914776) (lf 1071971070456479764) (lf 48929945329673)) (node (lf 62126769446957) (lf 8855220876281263800364) (lf 1153035865628344368) (lf 62126769446957)) (node (lf 119311441748167) (lf 806232304564568090) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 792721504743063584) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165839) (lf 138550948364346) (lf 972891879056801818) (lf 52229017165839)) (node (lf 3825639465) (lf 9298194936729743179822) (lf 1071977670881689670) (lf 3825639465)) (node (lf 1576329145255452702) (lf 15839396019) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358756543) (lf 127557308612712) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905424130181) (lf 7896107267041817853976) (lf 8191246169420499304480) (lf 125905424130181)) (node (lf 12685058221) (lf 9150666030031676768320) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798886) (lf 5903651732698609958920) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 6272631653468280750094) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 8781415869095107444750) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8486276979910565527582) (lf 1071977668331552800) (lf 8486285992611741450374)) (node (lf 1581121) (lf 9298167929425630068808) (lf 1581121) (lf 1581121)) (node (lf 62129454227497) (lf 1062937482116726792) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5570207763) (lf 3342687) (lf 1062937482922033172) (lf 5570207763)) (node (lf 130304007577765) (lf 8265006128515753967656) (lf 7969885246033140170794) (lf 130304007577765)) (node (lf 1044953874766045320) (lf 103366106644540) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132507192107185) (lf 693632417336082446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576584) (lf 94569274638376) (lf 6936696432321592819738) (lf 7969822190145161576584)) (node (lf 1080961229026328744) (lf 7822320301741961707564) (lf 9445804919216218685488) (lf 1080961229026328744)) (node (lf 53332287332425) (lf 114361223118884) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 129753379078180) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455674392) (lf 123159530176596) (lf 1071986464021921818) (lf 1297089471455674392)) (node (lf 34638710399003) (lf 8412616116499787612212) (lf 129757943038056) (lf 34638710399003)) (node (lf 141302345490649) (lf 720652915320291336) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926889590849) (lf 1071984264059142248) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 8191201123528620867598) (lf 11074117765)) (node (lf 128104984289447) (lf 8855301933377975222302) (lf 8191147092427720228900) (lf 128104984289447)) (node (lf 106115288670369) (lf 9372062998708729348180) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803303) (lf 8560054936911655288840) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981059645284720644) (lf 3309935) (lf 990885386442326036) (lf 10182981059645284720644)) (node (lf 61027123601455) (lf 8412670153098246389800) (lf 1071977669002641450) (lf 61027123601455)) (node (lf 131956429430984) (lf 15839158412) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464107210014896) (lf 738671712144752660) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094669) (lf 105564659515436) (lf 8191093043734633545754) (lf 10403094669)) (node (lf 93091568007182266614972436) (lf 9297969756748374245422) (lf 9445705846621486121020) (lf 93091568007182266614972436)) (node (lf 136903762043081) (lf 129754385956906) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114816699) (lf 114361021595696) (lf 17114816699) (lf 17114816699))) (node (node (lf 6644080675) (lf 139654620758136) (lf 7969759139746015428640) (lf 6644080675)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1071978771869712478) (lf 1548349)) (node (lf 9445746397716005126304) (lf 5903597689503081414664) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224751841) (lf 8559955861018387841038) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 1071971070053826574) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 6641602578033813061672) (lf 8781541981979301953572) (lf 8560118009301034107016)) (node (lf 1468220762355195910) (lf 9372063014101892137072) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9150666052578913616040) (lf 8560136001704948105224) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3539325) (lf 990895282047123476) (lf 14429659287)) (node (lf 7010555477762724118670) (lf 9371981909726180720680) (lf 936857585955946544) (lf 7010555477762724118670)) (node (lf 121510599237781) (lf 806234503185203220) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056403) (lf 792718206208180250) (lf 2056403) (lf 2056403))) (node (node (lf 990879889287708812) (lf 136351119769646) (lf 8560081968405024210970) (lf 990879889287708812)) (node (lf 1564851) (lf 8855337970971087274030) (lf 999913479773864006) (lf 1564851)) (node (lf 139103322218709) (lf 1044943977214443590) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 1153024868096147516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88253503491431971867082756) (lf 7084324427007554584600) (lf 9445525687243228184608) (lf 88253503491431971867082756)) (node (lf 106115557187765) (lf 8265096213702441074752) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132901) (lf 6272559592575707807752) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260675) (lf 6272613639069771235342) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812293645844612) (lf 3293511) (lf 1071986463216615438) (lf 900812293645844612)) (node (lf 1417261) (lf 8486285992607378423848) (lf 8560289139485441769508) (lf 1417261)) (node (lf 7047028745) (lf 999897532694511624) (lf 7047028745) (lf 7047028745)) (node (lf 1648379043718676526) (lf 990910674404835336) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 84628054252200188107210760) (lf 126454038577176) (lf 8560262109091584475156) (lf 84628054252200188107210760)) (node (lf 11216124826914795126824) (lf 7084360466799689891884) (lf 1062968271127117872) (lf 11216124826914795126824)) (node (lf 9076798002144061571270) (lf 972875936138199066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114389) (lf 972865489838211104) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357582479) (lf 123158187999296) (lf 129756331982874) (lf 88521357582479)) (node (lf 4362543129) (lf 7084387492795500675124) (lf 1071986466974711878) (lf 4362543129)) (node (lf 17114603743) (lf 120960776036440) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 120960775716952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6641602578041397330052) (lf 8265096191712208519192) (lf 9445624766435030515744) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 9372062987713613070400) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 936833394015420424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178773) (lf 936838891976294414) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 89070240841860) (lf 3195173) (lf 936845489046159374) (lf 89070240841860)) (node (lf 31339370061861) (lf 8486285987109820284958) (lf 8781650066171335786528) (lf 31339370061861)) (node (lf 70922862567457) (lf 9150611991234194735176) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642313) (lf 6936714436824497684488) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3391845) (lf 6936714443421567451156) (lf 14161191059)) (node (lf 103915460010125) (lf 9298023796645367906344) (lf 120960239091754) (lf 103915460010125)) (node (lf 1712271) (lf 13960110220) (lf 1712271) (lf 1712271)) (node (lf 132507191877809) (lf 792711609138413582) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 155033153003538) (lf 105564391079976) (lf 990879889286758426) (lf 155033153003538)) (node (lf 434227) (lf 9298167914032467279916) (lf 1062958376327626812) (lf 434227)) (node (lf 48933972287513) (lf 999897534573559844) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956185305) (lf 846770197829746730) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1297089473536073752) (lf 136354475212896) (lf 7305649331493499338784) (lf 1297089473536073752)) (node (lf 34638576050203) (lf 9371900851529957670964) (lf 1153052360450244718) (lf 34638576050203)) (node (lf 123709890961617) (lf 846753704886894600) (lf 123709890961617) (lf 123709890961617)) (node (lf 70926621089889) (lf 1153052355886841966) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 9445579720543152078862) (lf 1543577607)) (node (lf 101716168319113) (lf 8486403080700132130846) (lf 936852087592419364) (lf 101716168319113)) (node (lf 9445602264933595545776) (lf 9372026976508780085344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789388489) (lf 936845488643506184) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12147957909) (lf 3391859) (lf 6936768486617095995412) (lf 12147957909)) (node (lf 61026049777679) (lf 8412724196293774934056) (lf 8781695107665167712298) (lf 61026049777679)) (node (lf 14430150867) (lf 140754065391744) (lf 14430150867) (lf 14430150867)) (node (lf 9445818463007429755056) (lf 891794099475628052) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832607387) (lf 131952938975276) (lf 6494019610548032061466) (lf 14832607387)) (node (lf 134702322458773) (lf 9297996778346138517550) (lf 1071977670210601020) (lf 134702322458773)) (node (lf 136903762026697) (lf 114361223217200) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711438235534573684) (lf 1044931879969292336) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 11476967587) (lf 6346436649659320827928) (lf 1062942981285560352) (lf 11476967587)) (node (lf 33539064504365) (lf 9371810782835944980538) (lf 140753327849600) (lf 33539064504365)) (node (lf 15369789603) (lf 6936615357632695353352) (lf 15369789603) (lf 15369789603)) (node (lf 141303956250817) (lf 5903651735997144842254) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1122313) (lf 3408193) (lf 8560262105793049591822) (lf 1122313)) (node (lf 10994520702001000833058) (lf 8412490009113151242280) (lf 1044949473765949476) (lf 10994520702001000833058)) (node (lf 15503794375) (lf 135799082385416) (lf 15503794375) (lf 15503794375)) (node (lf 139104127590573) (lf 936857583271591944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3178881) (lf 936857584076898324) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 9372080988917983051816) (lf 1062958375522320432) (lf 8781505959783715618958)) (node (lf 1098999269854716052) (lf 114361222987796) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1728691) (lf 120956614967322) (lf 1728691) (lf 1728691))) (node (node (lf 990895282853150860) (lf 105565196386356) (lf 936852086921330714) (lf 990895282853150860)) (node (lf 1564823) (lf 8486511175887282241582) (lf 1153035867104739398) (lf 1564823)) (node (lf 138553499295956) (lf 118761215909976) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089087) (lf 999907978323411014) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608580) (lf 9371720692151699734552) (lf 990895282852429856) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 9150593972437638709312) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 936830095480487944) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 936836692953006094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11543879812) (lf 3490135) (lf 6051225691885624573972) (lf 11543879812)) (node (lf 33538393350181) (lf 6862999535715749363752) (lf 1153051257985826852) (lf 33538393350181)) (node (lf 114912455614601) (lf 1071955126732570632) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735727) (lf 8781623031379431981064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119307280507017) (lf 139648178307096) (lf 999920073488187412) (lf 119307280507017)) (node (lf 97318524526761) (lf 9297969755648862617644) (lf 1044956071641022512) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 891811143248035872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 129753110642720) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421577519247) (lf 136352327729216) (lf 8191327230915257237530) (lf 87421577519247)) (node (lf 12416622761) (lf 8486340042399976734772) (lf 1044953874765250648) (lf 12416622761)) (node (lf 1144037465621446814) (lf 129757271711838) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2105473) (lf 1071975467966120024) (lf 2105473) (lf 2105473))) (node (node (lf 8412526040113556504708) (lf 9150548914451132366872) (lf 1044949473497514016) (lf 8412526040113556504708)) (node (lf 96114251527134608856825886) (lf 8486457146985404858440) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 62129454243941) (lf 8559982879317617229832) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293461) (lf 8560027918612425900046) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 6936741461720796839950) (lf 286725)) (node (lf 11745435815) (lf 7084306415907579953182) (lf 8191327234213792120864) (lf 11745435815)) (node (lf 12819325103) (lf 8486466154184659615816) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243913) (lf 6936696422425988169736) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 148437157003279) (lf 3342681) (lf 6493974571253223391252) (lf 148437157003279)) (node (lf 95119232770189) (lf 8855247895680004816936) (lf 990888686453653546) (lf 95119232770189)) (node (lf 119311039013001) (lf 98416626597914) (lf 119311039013001) (lf 119311039013001)) (node (lf 70926084202601) (lf 1153042460013756424) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119307817394313) (lf 105563719991326) (lf 1062971567783002132) (lf 119307817394313)) (node (lf 132504104607919) (lf 9297996777246626889772) (lf 1062971569662050352) (lf 132504104607919)) (node (lf 48934106603545) (lf 135805525032992) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040503) (lf 846766899294863396) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 123158724870216) (lf 1044956070164627482) (lf 8191210140627843104910)) (node (lf 16711688377) (lf 8412580087702768582708) (lf 127558114476136) (lf 16711688377)) (node (lf 70925010280481) (lf 130857722863726) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023808625) (lf 130856648802414) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 1062946278612533262) (lf 2483200005)) (node (lf 57727112224777) (lf 8486313008707584557086) (lf 936842191987621924) (lf 57727112224777)) (node (lf 106115691323553) (lf 9298239987019668127816) (lf 106115691323553) (lf 106115691323553)) (node (lf 108807456308923179341512744) (lf 8191093033839028895752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29138736029715) (lf 3309929) (lf 8191093040436098662420) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 8412616109902717845544) (lf 990910676686536746) (lf 8707709976289488486564)) (node (lf 1826959) (lf 118756652015704) (lf 1826959) (lf 1826959)) (node (lf 141303419347121) (lf 999877191997833230) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627475) (lf 131952670539816) (lf 9445453626350655242266) (lf 12550627475)) (node (lf 1466531) (lf 9150666019036560490540) (lf 1071971073140834364) (lf 1466531)) (node (lf 66526426767385) (lf 846775147645337642) (lf 66526426767385) (lf 66526426767385)) (node (lf 9187586568371679461560) (lf 999892585160622122) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329817) (lf 131956831289446) (lf 8560027928508030550048) (lf 12953329817)) (node (lf 138001394393243) (lf 9371972909123995729972) (lf 8781650096957661364312) (lf 138001394393243)) (node (lf 141302345474209) (lf 999876092217769992) (lf 141302345474209) (lf 141302345474209)) (node (lf 116061638510494949099438144) (lf 6493920524759159963662) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 4764917767) (lf 3473717) (lf 8781541969884674048014) (lf 4764917767)) (node (lf 128104984289417) (lf 8855446048566051340318) (lf 9445579732637779984420) (lf 128104984289417)) (node (lf 827465) (lf 9150621013826612281444) (lf 827465) (lf 827465)) (node (lf 136905372803273) (lf 1062946278209880072) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3449251) (lf 8191147083631627206676) (lf 1237015)) (node (lf 97318524477583) (lf 8486529186987256873000) (lf 7969840213335401267248) (lf 97318524477583)) (node (lf 5704933397) (lf 114361222938638) (lf 5704933397) (lf 5704933397)) (node (lf 2007251) (lf 1044916486806503444) (lf 2007251) (lf 2007251))) (node (node (lf 14832377997) (lf 109962840309806) (lf 8560054946807259938842) (lf 14832377997)) (node (lf 9002857884217955877012) (lf 8486367060699206123566) (lf 1062977068025577532) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 129754386006064) (lf 136904298930329) (lf 136904298930329)) (node (lf 139105067180221) (lf 114361826902076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 24741763391523) (lf 8486258962213521129496) (lf 936845490254118944) (lf 24741763391523)) (node (lf 68723839311917) (lf 9371981919621785370682) (lf 1153052362329292910) (lf 68723839311917)) (node (lf 7047258149) (lf 8190993954647226564616) (lf 7047258149) (lf 7047258149)) (node (lf 9482770506747171569856) (lf 936833394418073614) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 1044956069359321102) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 6641611585233067819048) (lf 8191327236412815376420) (lf 102816082665643)) (node (lf 7047028807) (lf 806234502379896840) (lf 7047028807) (lf 7047028807)) (node (lf 1135039063399366828) (lf 972891877848842248) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 18143619768329) (lf 95667712540696) (lf 999913476418420756) (lf 18143619768329)) (node (lf 62126769446959) (lf 8264925065921484406828) (lf 1044949474571255856) (lf 62126769446959)) (node (lf 103367511405016791359471638) (lf 1044933529773604884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131093) (lf 1153006176398475290) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 105565599039546) (lf 990900780007997466) (lf 52229017165851)) (node (lf 9076653869361316282518) (lf 9371972905825460846638) (lf 999920076843630662) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 122059750793310) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 118761215590488) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 95119098552453) (lf 9297996766251510611992) (lf 936857584882204704) (lf 95119098552453)) (node (lf 12953559213) (lf 8855473088855513284672) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 1062930885046861832) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 1062937482519379982) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1161947396767268868) (lf 3293467) (lf 8191120058735328051214) (lf 1161947396767268868)) (node (lf 11745419399) (lf 6862963501421172195358) (lf 999920074293493792) (lf 11745419399)) (node (lf 17114325167) (lf 8486511190180933402696) (lf 17114325167) (lf 17114325167)) (node (lf 57731273269289) (lf 990879888078798856) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1204243) (lf 3277151) (lf 990879888884105236) (lf 1204243)) (node (lf 130303739125901) (lf 9297996775047603634216) (lf 1062952877561446442) (lf 130303739125901)) (node (lf 972891882211819656) (lf 98417700339754) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192107241) (lf 1071986462813962248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969714099905612644488) (lf 123155906297886) (lf 6051252716781923729434) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 8855301941074556616748) (lf 9445777897618454413360) (lf 132504104607913)) (node (lf 66526426882121) (lf 846775147242684452) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089207) (lf 120957286055972) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 136352864600136) (lf 8781650062872800903194) (lf 35736342749209)) (node (lf 9150449853405299277976) (lf 9371810779537410097204) (lf 1044957173300133982) (lf 9150449853405299277976)) (node (lf 141302345490653) (lf 639588122027474952) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023743041) (lf 1071978766501003358) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 936852086116024334) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 9371783745845017919518) (lf 936845490522554404) (lf 89464347826474012186542088)) (node (lf 106115557105825) (lf 9150548947436481200212) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835916005) (lf 7305676339897124077576) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182981044251920580612) (lf 3244399) (lf 9445471637450629873684) (lf 10182981044251920580612)) (node (lf 26941189349391) (lf 9371846801737359360040) (lf 999920074964582442) (lf 26941189349391)) (node (lf 16174948553) (lf 135804585345118) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 1152999579328708622) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805797005) (lf 95669054717996) (lf 936838892781600794) (lf 10805797005)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 8560262131081817030716) (lf 64324987297813)) (node (lf 136903762043093) (lf 972875937211940906) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615675) (lf 1153014972491497514) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453079192) (lf 138554572243056) (lf 6494019613846566944800) (lf 1008911880453079192)) (node (lf 9224227824150620029098) (lf 9372062981116543303732) (lf 9445804941206451241048) (lf 9224227824150620029098)) (node (lf 141302345375905) (lf 1152998479548645384) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358904001) (lf 7969660050658608447502) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 999913476015767566) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 9371981904228622581790) (lf 8191246171619522560036) (lf 8560081976655523119240)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 7969840191345168711688) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893331) (lf 3375485) (lf 9445525680646158417940) (lf 10268893331)) (node (lf 96218744414351) (lf 8855473075661373751336) (lf 1062952877964099632) (lf 96218744414351)) (node (lf 119311307530389) (lf 1153019920428040206) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 720660612170121242) (lf 2023635) (lf 2023635))) (node (node (lf 14832607381) (lf 125356003328046) (lf 7969786158045244817434) (lf 14832607381)) (node (lf 1515687) (lf 8265042160611307880494) (lf 9445804925813288452156) (lf 1515687)) (node (lf 9150593986187843240088) (lf 1071960077420576828) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 139104664527069) (lf 1044938477039059004) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357437477) (lf 6420241640352802766872) (lf 8560081971703559094304) (lf 55528357437477)) (node (lf 11658900736126696767532) (lf 9150485886046581620800) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 128108474425509) (lf 5682263782215928414216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162371) (lf 1062934183984447502) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 1062971567380348942) (lf 110512261111941)) (node (lf 102266259734699) (lf 7822203205952626606120) (lf 1044956070835716132) (lf 102266259734699)) (node (lf 57729259986953) (lf 114361222889480) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 129756331835400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31338296188937) (lf 116558433779736) (lf 1153035863749296148) (lf 31338296188937)) (node (lf 62126769446953) (lf 9150368781461153497132) (lf 990910677089189936) (lf 62126769446953)) (node (lf 119311441748119) (lf 1112477079225761818) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 846764700271607840) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 109964048269376) (lf 120960238960666) (lf 52228882915343)) (node (lf 3825639449) (lf 9371981913024715604014) (lf 1153042464174506054) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 16577822928) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 140204578824415) (lf 15839395980) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229502117) (lf 8412616101106624823320) (lf 8560181050895361425440) (lf 125906229502117)) (node (lf 16980091061) (lf 9298239982621621616704) (lf 16980091061) (lf 16980091061)) (node (lf 128108608643271) (lf 6051225685288554807304) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260687) (lf 6493992582353198022670) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 9445498655749859262478) (lf 1204359)) (node (lf 1384489) (lf 9297933719155262193694) (lf 1153042461624369184) (lf 1384489)) (node (lf 35738222010417) (lf 9371954905720602493000) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500738633) (lf 8781370829800298774536) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3375457) (lf 8781370836397368541204) (lf 1812127763)) (node (lf 103915728511117) (lf 8412580081105698816040) (lf 990900781081739306) (lf 103915728511117)) (node (lf 1712327) (lf 108863664783430) (lf 1712327) (lf 1712327)) (node (lf 141303419363561) (lf 720654015100354574) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822190145161560200) (lf 95668786282536) (lf 7305631313796454940698) (lf 7969822190145161560200)) (node (lf 1080969475564880044) (lf 8486403088396713525292) (lf 936857586761252924) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 114360216117284) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024345) (lf 1071946880663797796) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10625756967207516225560) (lf 123159664394326) (lf 1153051257314738202) (lf 10625756967207516225560)) (node (lf 33539064422427) (lf 8486403092794760036404) (lf 1153049061915361384) (lf 33539064422427)) (node (lf 141302345490641) (lf 738667313829806088) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525345) (lf 1153049057351958632) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 8560136005003482988558) (lf 11074183301)) (node (lf 128104447402121) (lf 9150449838557864919070) (lf 1062946280088928292) (lf 128104447402121)) (node (lf 141300197695649) (lf 9150593984532266614870) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404873) (lf 8781415865796572561416) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190675) (lf 3342703) (lf 8560054943508725055508) (lf 99516071190675)) (node (lf 61026184060943) (lf 9150539916047970631720) (lf 1062971569259397162) (lf 61026184060943)) (node (lf 1728595) (lf 130853897338990) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 765693309909024788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328853) (lf 109962706092076) (lf 8560027925209495666714) (lf 14832328853)) (node (lf 103916265447589) (lf 7084387489496965791790) (lf 999920076172542012) (lf 103916265447589)) (node (lf 119311441666201) (lf 1071955129014272042) (lf 119311441666201) (lf 119311441666201)) (node (lf 139654890217658) (lf 972874285931233328) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 2886000675) (lf 139654889193596) (lf 990885387247632416) (lf 2886000675)) (node (lf 35738222026805) (lf 8486367067296275890234) (lf 129757943136360) (lf 35738222026805)) (node (lf 6913040483) (lf 6051171642093026263048) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 1062930885449515022) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3277117) (lf 1153035863346642958) (lf 13355901063)) (node (lf 1400875) (lf 6862963506918730334248) (lf 972891879727890468) (lf 1400875)) (node (lf 1468229558448218118) (lf 9372081028500401651824) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 139104396091621) (lf 1062952875279745032) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546515) (lf 3359103) (lf 8191201126827155750932) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 9150666016837537234984) (lf 7969885249331675054128) (lf 8781505959783715651750)) (node (lf 990910679573217428) (lf 806237801720135700) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056371) (lf 891797398010511386) (lf 2056371) (lf 2056371))) (node (node (lf 990895282853200020) (lf 138550143057966) (lf 1062946279417839642) (lf 990895282853200020)) (node (lf 1466535) (lf 9150485876150976970798) (lf 1044949476047650886) (lf 1466535)) (node (lf 15101305045) (lf 129755661099078) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131196) (lf 114362497990726) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044227608610) (lf 7379472332187444281368) (lf 7305757417884556427296) (lf 88255274414894044227608610)) (node (lf 12953559227) (lf 8855392024062220468288) (lf 12953559227) (lf 12953559227)) (node (lf 134705812644005) (lf 6493920521460625080328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3318163) (lf 6493974567954688507918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793297612932) (lf 3342663) (lf 1153051256509431822) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 9150368779262130241576) (lf 1062971568856743972) (lf 26941055131685)) (node (lf 57730333745161) (lf 1044933528968298504) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648386740367253550) (lf 8191327221019652587528) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84122774184073) (lf 131951596797976) (lf 1062968269248069652) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 7379508371979579588652) (lf 8781623053369664536624) (lf 11216124835161333678124)) (node (lf 9076798002144061571222) (lf 1044933530176258074) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114357) (lf 120957017620512) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326807) (lf 125357211287616) (lf 1071971070859132954) (lf 122606352326807)) (node (lf 8120639529) (lf 7379535397975390371892) (lf 1153051260267528262) (lf 8120639529)) (node (lf 17114587351) (lf 999917876545306712) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 999917873928061016) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113757855906) (lf 8412670144302153367576) (lf 972891879459455008) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 7969687068957837836296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195157) (lf 7969732108252646506510) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 7969786151448175050766) (lf 1089541)) (node (lf 26940786647049) (lf 8855220868584682405918) (lf 1062977066146529312) (lf 26940786647049)) (node (lf 70922862469153) (lf 9150620998433449492552) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642281) (lf 7305649318299359805448) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3408231) (lf 7305649324896429572116) (lf 10403111059)) (node (lf 130304812884133) (lf 9371810772940340330536) (lf 999913477894815786) (lf 130304812884133)) (node (lf 1827015) (lf 13959790711) (lf 1827015) (lf 1827015)) (node (lf 141303419347177) (lf 891790800940744718) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 155035032076315) (lf 109962437656616) (lf 8191075029336124031002) (lf 155035032076315)) (node (lf 483379) (lf 9371954890327439704108) (lf 9445624781828193304636) (lf 483379)) (node (lf 66526426865689) (lf 129754385907748) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 891806194103533610) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829785) (lf 138553498501216) (lf 936838893184253984) (lf 10805829785)) (node (lf 67623924883483) (lf 8486511179185817124916) (lf 999920078051590232) (lf 67623924883483)) (node (lf 141302345474265) (lf 891789701160681480) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926621089857) (lf 5682263785514463297550) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 936857583674245134) (lf 2617319431)) (node (lf 128105521160357) (lf 8855337962174994251806) (lf 7969840206738331500580) (lf 128105521160357)) (node (lf 9445602264933595545760) (lf 9298276029010826690656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789388457) (lf 7969786148149640167432) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516071190661) (lf 3539315) (lf 7305703368091958116372) (lf 99516071190661)) (node (lf 97318524510375) (lf 8855446054063609479208) (lf 9445777894319919530026) (lf 97318524510375)) (node (lf 14295916691) (lf 1112477078420455438) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 114359142547476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805747853) (lf 138550008840236) (lf 7305676349792728727578) (lf 10805747853)) (node (lf 6936804533563976614036) (lf 7379562416274619760686) (lf 1153042463503417404) (lf 6936804533563976614036)) (node (lf 119311307448473) (lf 972875937614594096) (lf 119311307448473) (lf 119311307448473)) (node (lf 14020102025499227619388) (lf 129754184384560) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15235063971) (lf 6420223625954293252120) (lf 8781415878990712094752) (lf 15235063971)) (node (lf 68723570860085) (lf 8855337977568157040698) (lf 1062977070307278942) (lf 68723570860085)) (node (lf 15504007331) (lf 7305550239107557474312) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 6051225688587089690638) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 1062968268845416462) (lf 22541666164743)) (node (lf 1342097980676988962) (lf 8486276985408123666472) (lf 129756332064804) (lf 1342097980676988962)) (node (lf 15503909063) (lf 806222407751811080) (lf 15503909063) (lf 15503909063)) (node (lf 138554573168868) (lf 7969885227341442498568) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14429642887) (lf 3309953) (lf 990900779605344276) (lf 14429642887)) (node (lf 8781505959233624260750) (lf 6641611587432091074604) (lf 9445624775231123537968) (lf 8781505959233624260750)) (node (lf 1761367) (lf 135803645886484) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 999883789067599898) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 109963242962996) (lf 8191201130125690634266) (lf 1302559)) (node (lf 2023615) (lf 8855446057362144362542) (lf 990910678565584966) (lf 2023615)) (node (lf 1826911) (lf 14765654067) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 1044943974597197894) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 95119098552483) (lf 7822203197156533583896) (lf 8191201133424225517600) (lf 95119098552483)) (node (lf 12685107373) (lf 9298167925027583557696) (lf 12685107373) (lf 12685107373)) (node (lf 1062977070778040484) (lf 7969660047360073564168) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211529) (lf 7969714093854136991758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171471) (lf 3539287) (lf 6493947549655459119124) (lf 1171471)) (node (lf 97318390292645) (lf 7084360464600666636328) (lf 6936768498711723900970) (lf 97318390292645)) (node (lf 128107668906183) (lf 1153019920025387016) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114718439) (lf 999920072682881032) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954912905) (lf 92369580261406) (lf 1044956069761974292) (lf 88520954912905)) (node (lf 106114751783085) (lf 9371756731943835041836) (lf 129757137469488) (lf 106114751783085)) (node (lf 1777753) (lf 114361223086112) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 1071944681640542240) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 138551351017536) (lf 8560262112390119358490) (lf 105014032031887)) (node (lf 12416622745) (lf 8855274923874838855732) (lf 129756869296216) (lf 12416622745)) (node (lf 1843297) (lf 1071978769118249054) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 1153040261258936408) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113757855876) (lf 9150593950447406153752) (lf 129756332032032) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 8855392028460266979400) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755045) (lf 1062934183581794312) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326229) (lf 1062939681542668302) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 7305676343195658960910) (lf 155655)) (node (lf 15503532199) (lf 8855193846986918133790) (lf 8560262115688654241824) (lf 15503532199)) (node (lf 12819325087) (lf 8855401035659521736776) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243881) (lf 7305631303900850290696) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1215997190170861574) (lf 3162463) (lf 7305631310497920057364) (lf 1215997190170861574)) (node (lf 130303739125925) (lf 9297969753449839362088) (lf 8560081977201117233194) (lf 130303739125925)) (node (lf 128107132035209) (lf 135800021942298) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856913457) (lf 8560289124092278980616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428072601) (lf 109961766567966) (lf 1062977065341222932) (lf 119309428072601)) (node (lf 106114751766697) (lf 9371783753541599313964) (lf 9445732861622180626480) (lf 106114751766697)) (node (lf 53332287348809) (lf 1071955128343183392) (lf 53332287348809) (lf 53332287348809)) (node (lf 974951) (lf 891802895568650276) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 125357748158536) (lf 129757137289242) (lf 8191210140627843072142)) (node (lf 12416524441) (lf 8486367063997741006900) (lf 15839494352) (lf 12416524441)) (node (lf 1585337444088922144) (lf 135805659873390) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70927023808609) (lf 140752253452416) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 172037) (lf 3457321) (lf 8781442890692871716878) (lf 172037)) (node (lf 31339370061833) (lf 9297969747952281223198) (lf 8191120070829955956772) (lf 31339370061833)) (node (lf 141300197744817) (lf 9372026963314640552008) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751456828358694338600) (lf 1062939681140015112) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801122323) (lf 3342697) (lf 8560027921910960783380) (lf 46732801122323)) (node (lf 8707655931444491223180) (lf 8486403086197690269736) (lf 8560262121186212380714) (lf 8707655931444491223180)) (node (lf 1958031) (lf 14765416588) (lf 1958031) (lf 1958031)) (node (lf 132507057660081) (lf 1044913188271620110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008776339) (lf 136350717116456) (lf 6493992588950267789338) (lf 102815008776339)) (node (lf 1466515) (lf 6862999539014284247086) (lf 1153035866433650748) (lf 1466515)) (node (lf 103972048137830297584173128) (lf 891811143919124522) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9445854497302006923448) (lf 1044928581434409002) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15100813465) (lf 136354877866086) (lf 1062939682750627872) (lf 15100813465)) (node (lf 105015911211163) (lf 9371981916323250487348) (lf 1062977069904625752) (lf 105015911211163)) (node (lf 141302345441489) (lf 1044912088491556872) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002361) (lf 6936642382528994508814) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9445624756539425865742) (lf 4765048839)) (node (lf 128105521160329) (lf 9150593953745941037086) (lf 936857585150640164) (lf 128105521160329)) (node (lf 6778691657) (lf 9150666049822886068324) (lf 6778691657) (lf 6778691657)) (node (lf 136905372803241) (lf 9445525674049088651272) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2080579607) (lf 3539321) (lf 8560081965106489327636) (lf 2080579607)) (node (lf 131403519221927) (lf 8855464068462118993960) (lf 990895283926171696) (lf 131403519221927)) (node (lf 5973385237) (lf 1044933529370951694) (lf 5973385237) (lf 5973385237)) (node (lf 2007219) (lf 129752305336340) (lf 2007219) (lf 2007219))) (node (node (lf 14832607393) (lf 116559910174766) (lf 1062942980882907162) (lf 14832607393)) (node (lf 93696104730989123072213014) (lf 8855301942174068244526) (lf 9445777904215524180028) (lf 93696104730989123072213014)) (node (lf 136903761928345) (lf 1071955129416925232) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224719069) (lf 972880883000999996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29139809902627) (lf 8855193843688383250456) (lf 7969786161343779700768) (lf 29139809902627)) (node (lf 68723570810925) (lf 9298239979323086733370) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 8559928836122088685576) (lf 7852564517) (lf 7852564517)) (node (lf 9482770506746634698944) (lf 7969687072256372719630) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205152083657170950) (lf 3260741) (lf 129757137190926) (lf 9740205152083657170950)) (node (lf 102815948431523) (lf 6862972514117985091624) (lf 1062968270321811492) (lf 102815948431523)) (node (lf 4899528713) (lf 806237800914829320) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 120960238813192) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 98966247473176) (lf 1044949472692207636) (lf 18143619751945)) (node (lf 35737416605737) (lf 8412499018511429255212) (lf 129756332163120) (lf 35737416605737)) (node (lf 103367511432038939215052822) (lf 129754385776660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131061) (lf 738678309214519328) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022421519) (lf 109963645616186) (lf 8560181047596826542106) (lf 18144022421519)) (node (lf 1515577) (lf 8855473078959908634670) (lf 1044956073117417542) (lf 1515577)) (node (lf 1576329145255452758) (lf 127557308932200) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304358985951) (lf 14765654156) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905692598437) (lf 7822284261949826400280) (lf 7969885240535582031904) (lf 125905692598437)) (node (lf 139101174472877) (lf 9298194946625347829824) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029942616135) (lf 8781316786604770230280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162383) (lf 8781370833098833657870) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 8560054940210190172174) (lf 1106053)) (node (lf 15503581351) (lf 7084324430306089467934) (lf 1044956070567280672) (lf 15503581351)) (node (lf 17114325151) (lf 8855446071655795523656) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642341) (lf 8191075019440519381000) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 3293535) (lf 8191075026037589147668) (lf 1543675923)) (node (lf 103915728511141) (lf 9371783751342576058408) (lf 9445579735936314867754) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 135801095684138) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419363565) (lf 1153051256106778632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822190145161576596) (lf 131951999451166) (lf 6272613645666841002010) (lf 7969822190145161576596)) (node (lf 864788446912544936) (lf 9298023798844391161900) (lf 1071986465498316848) (lf 864788446912544936)) (node (lf 48934106505241) (lf 891811143516471332) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023655) (lf 999889286625738788) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 138551887888456) (lf 1062977065743876122) (lf 53328528793625)) (node (lf 1531963) (lf 7822320306140008218676) (lf 129757271949406) (lf 1531963)) (node (lf 123710025212065) (lf 666609719791747080) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023611969) (lf 1153043559793819742) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 7969840194643703595022) (lf 11074084997)) (node (lf 92919941079177) (lf 7822284265248361283614) (lf 7969786163542802956324) (lf 92919941079177)) (node (lf 141300197728433) (lf 9150593983432754987092) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608659657) (lf 936842190108573704) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182981059645284720658) (lf 3260783) (lf 6494019607249497178132) (lf 10182981059645284720658)) (node (lf 61026184060971) (lf 7896161319033439420456) (lf 1044956071238369322) (lf 61026184060971)) (node (lf 16175079633) (lf 127555362455656) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 693635715870965780) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12684894363) (lf 98967589650476) (lf 7969732114849716273178) (lf 12684894363)) (node (lf 93091568025198314593337380) (lf 8855247898978539700270) (lf 1062968271932424252) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 999897534976213034) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114833147) (lf 846773496364630064) (lf 17114833147) (lf 17114833147))) (node (node (lf 1335331) (lf 139654083887216) (lf 7305676353091263610912) (lf 1335331)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 1044957174105440350) (lf 9224227824150620029082)) (node (lf 9445746397716005191888) (lf 5460875831733246869512) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358772929) (lf 990873291411587086) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 1044949472289554446) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 9372026940224896368670) (lf 8560181053094384680996) (lf 8560118005452542083208)) (node (lf 56630687899719) (lf 9372026979807314968678) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855486620552901755048) (lf 990895281241817096) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671562903) (lf 3416479) (lf 936852086518677524) (lf 10671562903)) (node (lf 105015105904783) (lf 9150620980841263448104) (lf 8781496952580097933360) (lf 105015105904783)) (node (lf 121510330785941) (lf 806229005626982420) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 738675010679635994) (lf 2023603) (lf 2023603))) (node (node (lf 14832607373) (lf 126455514972206) (lf 990888685379911706) (lf 14832607373)) (node (lf 1515671) (lf 8412616113201252728878) (lf 972891882009591878) (lf 1515671)) (node (lf 9150593986187843141784) (lf 114362498310214) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104664395965) (lf 129754989690940) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 6641602569237720039448) (lf 1062946279820492832) (lf 55528894308389)) (node (lf 11658900734477227950124) (lf 9298059838636526469184) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 130307497681061) (lf 5903624711100845686792) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195139) (lf 8781343811501069385742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 756688309476966532) (lf 3227975) (lf 1062977064938569742) (lf 756688309476966532)) (node (lf 102266125508770) (lf 8264925063722461151272) (lf 129757137371172) (lf 102266125508770)) (node (lf 7047159881) (lf 135803645788168) (lf 7047159881) (lf 7047159881)) (node (lf 69826438291503) (lf 1071971069651173384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233353) (lf 123155503644696) (lf 990910675210141716) (lf 48930482233353)) (node (lf 11215908654132681343016) (lf 9371729710346070769708) (lf 8191327243009885143088) (lf 11215908654132681343016)) (node (lf 122610110881943) (lf 806241100657721370) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 891800696545394720) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 116561118134336) (lf 999913476821073946) (lf 88521357615247)) (node (lf 8120639541) (lf 9372026949020989390894) (lf 1062971571138445382) (lf 8120639541)) (node (lf 1576329145188270110) (lf 130855843815534) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 140203773386943) (lf 130855843496046) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565637) (lf 8855337958876459368472) (lf 1062958374448578592) (lf 125905692565637)) (node (lf 9298023808194401697964) (lf 9372026958916594040896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394310) (lf 6493947543058389352456) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293455) (lf 6936714440123032567822) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 6936768483318561112078) (lf 1335431)) (node (lf 26940786663461) (lf 9371720695450234617886) (lf 8560289137286418513952) (lf 26940786663461)) (node (lf 35738221944865) (lf 8486529204579442917448) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500738601) (lf 6272631650169745866760) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 3514795) (lf 9445453623052120358932) (lf 10134659219)) (node (lf 130304812916909) (lf 8855301938875533361192) (lf 8560181056392919564330) (lf 130304812916909)) (node (lf 1827025) (lf 135802974732358) (lf 1827025) (lf 1827025)) (node (lf 132507192074449) (lf 738668413609869326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 98967321215016) (lf 936836693758312474) (lf 1269787)) (node (lf 1080969475564880040) (lf 8855337969871575646252) (lf 990900782289698876) (lf 1080969475564880040)) (node (lf 53332287332377) (lf 972875936809287716) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943288) (lf 1153011673956614180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1297089473536073758) (lf 139652339056726) (lf 6272631663363885400096) (lf 1297089473536073758)) (node (lf 67624059232299) (lf 8855337974269622157364) (lf 130857723101294) (lf 67624059232299)) (node (lf 123710025113761) (lf 765688911594078216) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889525313) (lf 130857722544238) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1062952875682398222) (lf 1105927)) (node (lf 97318121808009) (lf 7896107270340352737310) (lf 8781442902787499622436) (lf 97318121808009)) (node (lf 141300197630113) (lf 8855473100950141190230) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404841) (lf 6936768480020026228744) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12147925139) (lf 3482023) (lf 1062942980480253972) (lf 12147925139)) (node (lf 61026049810471) (lf 8265105207707556298792) (lf 8781650071668893925418) (lf 61026049810471)) (node (lf 5839167571) (lf 135805659086958) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 792714907673296916) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684845197) (lf 125355869110316) (lf 1062939682347974682) (lf 12684845197)) (node (lf 101716973625493) (lf 8855274920576303972398) (lf 1044956072446328892) (lf 101716973625493)) (node (lf 123709622493385) (lf 846775148047990832) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072701) (lf 120958091362352) (lf 2072701) (lf 2072701))) (node (node (lf 6644129827) (lf 6346391613663047041048) (lf 8191120068630932701216) (lf 6644129827)) (node (lf 35738222026797) (lf 8855301948771138011194) (lf 1071984269427851368) (lf 35738222026797)) (node (lf 1594330349893869602) (lf 6272532570977943535624) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 141304224686273) (lf 8781316789903305113614) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13356032135) (lf 3309887) (lf 990910674807488526) (lf 13356032135)) (node (lf 25841543503907) (lf 7084324435803647606824) (lf 120960239042596) (lf 25841543503907)) (node (lf 1468229559387742214) (lf 9372081032898448162936) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132507057823917) (lf 8781496930589865377800) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642899) (lf 3383707) (lf 1062952876085051412) (lf 14429642899)) (node (lf 8781442908838841073806) (lf 9372026945722454507560) (lf 990900781484392496) (lf 8781442908838841073806)) (node (lf 1098997070630109332) (lf 806241100255068180) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1859795) (lf 114359545200666) (lf 1859795) (lf 1859795))) (node (node (lf 990895282853200012) (lf 139649654702126) (lf 8781442897289941483546) (lf 990895282853200012)) (node (lf 1466519) (lf 9371846805035894243374) (lf 129756332343366) (lf 1466519)) (node (lf 16980386013) (lf 1071965574978715718) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 972886380559138886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274378863047984037892) (lf 7822194189957278826520) (lf 936852087323983904) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 9371900858127027437632) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079461) (lf 6936642379230459625480) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326211) (lf 6936696425724523053070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652502150) (lf 3195219) (lf 9445804900524521013262) (lf 900812294652502150)) (node (lf 33538393350187) (lf 9297942731852075089960) (lf 8781650068370359042084) (lf 33538393350187)) (node (lf 119311039013063) (lf 1112516660436992008) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503584177088541540398) (lf 8560262102494514708488) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 88520954929289) (lf 136349643374616) (lf 8781623037976501747732) (lf 88520954929289)) (node (lf 11216124835161333678120) (lf 8264952087519248678956) (lf 9445705840024416354352) (lf 11216124835161333678120)) (node (lf 9076770979996205891734) (lf 806237802525442080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 999887087602483232) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282383) (lf 126456722931776) (lf 1153035864151949338) (lf 105014166282383)) (node (lf 8120639513) (lf 7896044232040197341236) (lf 120960776274008) (lf 8120639513)) (node (lf 14967038111) (lf 129756869058648) (lf 14967038111) (lf 14967038111)) (node (lf 9445881518900173848766) (lf 1044953870201847896) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412490009117514285188) (lf 9150539907251877609496) (lf 120960239009824) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 7896161336625625464904) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 990876589543866376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227925) (lf 990882087504740366) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1409359877) (lf 3260709) (lf 990888684574605326) (lf 1409359877)) (node (lf 57727649128485) (lf 9371729702649489375262) (lf 1071986464424575008) (lf 57727649128485)) (node (lf 96718788228421268288241712) (lf 9298194951023394340936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129453998121) (lf 936838891573641224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161207443) (lf 3457383) (lf 936838892378947604) (lf 14161207443)) (node (lf 130303739076749) (lf 7822320299542938452008) (lf 129756332113962) (lf 130303739076749)) (node (lf 1958087) (lf 16577593484) (lf 1958087) (lf 1958087)) (node (lf 132507057856721) (lf 114358739894286) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 155035032051730) (lf 116559507521576) (lf 8560009910810986151962) (lf 155035032051730)) (node (lf 417827) (lf 8486529189186280128556) (lf 120960239239228) (lf 417827)) (node (lf 66526963769417) (lf 1071955128611618852) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360920) (lf 114360618942506) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12953329823) (lf 139653010145376) (lf 7969732118148251156512) (lf 12953329823)) (node (lf 105016045559979) (lf 9150593965840568942644) (lf 1044956074325377112) (lf 105016045559979)) (node (lf 123709890961569) (lf 114358605643784) (lf 123709890961569) (lf 123709890961569)) (node (lf 70926620958785) (lf 5903624714399380570126) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 7969885230639977381902) (lf 4764803079)) (node (lf 128104447385737) (lf 9150485867354883948574) (lf 990895283120865316) (lf 128104447385737)) (node (lf 9445602264933595480224) (lf 9372063005305799114848) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 990888684171952136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136316053) (lf 3252619) (lf 936845489448812564) (lf 117110136316053)) (node (lf 105015240155307) (lf 9150593959243499175976) (lf 1071986465095663658) (lf 105015240155307)) (node (lf 14430134419) (lf 806237801317482510) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 972858892768444436) (lf 2023669) (lf 2023669))) (node (node (lf 12684894357) (lf 98967723868206) (lf 936842191316533274) (lf 12684894357)) (node (lf 9002857885867424759972) (lf 7822284274044454305838) (lf 8560289152679581302844) (lf 9002857885867424759972)) (node (lf 136903762026649) (lf 120958292983856) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304224768237) (lf 1071953477733564464) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11476983971) (lf 6641584554839210524696) (lf 9445498665645463912480) (lf 11476983971)) (node (lf 68723570860077) (lf 9298059835337991585850) (lf 1071986468585324638) (lf 68723570860077)) (node (lf 126459139874978) (lf 936826796945555464) (lf 126459139874978) (lf 126459139874978)) (node (lf 141303419248833) (lf 6272586617472006963214) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 8781623034677966864398) (lf 9740061028098481635332)) (node (lf 1342104577880981547) (lf 8855211866882985787432) (lf 1071971071530221604) (lf 1342104577880981547)) (node (lf 1035945575462789254) (lf 806225706286743560) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131957302001836) (lf 990900778800037896) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7895918115861830975622) (lf 86871619387416) (lf 1062958373643272212) (lf 7895918115861830975622)) (node (lf 1450033) (lf 7084333445201925619756) (lf 972891880533196848) (lf 1450033)) (node (lf 52232775721031) (lf 972875935735545876) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 1044919785341386778) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454295) (lf 125356405981236) (lf 1062952876487704602) (lf 18144022454295)) (node (lf 1368215) (lf 9371954891426951331886) (lf 8560262136579375169606) (lf 1368215)) (node (lf 69825498701911) (lf 14765654195) (lf 69825498701911) (lf 69825498701911)) (node (lf 69827243663455) (lf 129755660779590) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125905692565667) (lf 6862999526919656341528) (lf 1062952876890357792) (lf 125905692565667)) (node (lf 16980091067) (lf 9371954901322555981888) (lf 16980091067) (lf 16980091067)) (node (lf 1099005867797004452) (lf 990873291008933896) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227913) (lf 990879888481452046) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1215997190170861574) (lf 3211609) (lf 936833394820726804) (lf 1215997190170861574)) (node (lf 97318390292621) (lf 7379508369780556333096) (lf 7305703380186586021930) (lf 97318390292621)) (node (lf 119310502125705) (lf 98415821291534) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718383) (lf 1044956068956667912) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094446217) (lf 94568603549726) (lf 129757137240084) (lf 101715094446217)) (node (lf 132503030849709) (lf 7084387488397454164012) (lf 1071977669405294640) (lf 132503030849709)) (node (lf 53332287348821) (lf 135803645984800) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 1153009474933358624) (lf 16443547829) (lf 16443547829))) (node (node (lf 7010483411371519295630) (lf 139650862661696) (lf 1062968269650722842) (lf 7010483411371519295630)) (node (lf 16711622837) (lf 9371783757939645825076) (lf 1071975472529522776) (lf 16711622837)) (node (lf 70925010329689) (lf 129757942800488) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023841393) (lf 122060555780190) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 9372026936926361485336) (lf 1071971071261786144) (lf 3154452519)) (node (lf 12953575599) (lf 9150539933640156676168) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498697) (lf 6051252706886319079432) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227927) (lf 8781388847497343172622) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p38541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c343bb47238e161c8a1a0c321068117ce38785f2a7971c3c9e545f78e1e17da2f7c70f0bdd17ae38785ea8be31c3c2f845f58e1e17d2279c71109e513ee38884fa89eb1c4427a44f98e2213e2a45c6cf291551463d89450a8530a1ca1846418c8250a2457c56b115e2236458888ca9e709f4a18544783e61bfca2354f18eba314aa77c02f0376006a459c891116553b63ae8674a9d710cca7354e9806a07daa73c04b29cd0b2e21282cb062d539e02683648c47179c31154e5803e03ac03047e590b21f929f3c10500f3091403bc077001e01e29e7c03f279d07f61a386bd27ce21220fac1fd002607d2a71c00900bd53862448070a9bf091c1b254dd90662032426c34710be2132a5bc71b0aa1201e4658806902f52dc40b54db870210e2a6cc6530ca216e42fb54d7805e08fc0fe53cf81de11ac0304adb86464f3a56ccad915821e1c56d54d5859e0d92a69c049005a01baa64c4012992061aa68c383296a042a1d7c323080e0ebaa67c0ef00c153364bf89730f0e25eaa65c323075d53261a7843889ef1c4427b54c7a91e0642402c805015a23243f954c5882e0bd2a61c1bb04dd530625d86dc917722ec35e54bfa2ee0e5495154bd802e07daa5dc01703e552ae40294ab032952e69ea884ea96f22c43f047f58fba1f7e46587f480d322fc3ef806780d2000403354b586b610e2a59c2f90fbe22fc41d54b181621fde45f87f6a95f0644a56c8052957232440846958d2a1c6c3e054a98092529e0158072a94b105c0cb54a3812202aaa50c02f020608ec03c549f8e620eb2a4ec2852861526e0dd81f2879b0e541e6485191962142546ca8d076a2a1aa4cc383087120ae1e6882b1192213aa4bd4870359525607e8070a9270a1455f5491806606ec14281f290ab22c442a548f9162205aa46c82b119220daa45c3550db217c2405c8b11015522638d86950f95521e214843506c9521619383250035520e1ca8930907b224441e548182e605dc1b2547f8402079241fc70d081220fa3bac70d0ee951f604c801a8ec31cac382877f0cda1d82a3dc32101760df41a043ab86460eaaa3cc08100c21f9e3f388c90fb50eae20383aaa8ef018ca3ac8bf0fbd1c9e3858726a7e31c2c9f8547387164fc2a38c54f0a961eac46bc6f311ab191ca3748d389a605420bfc34f069605fa42ec85d10be234c39e485b91ae235220fc85b083d51be38583890e4151b60b6811aa8d70d6c2205469835210fa431c8cb10c5519e1af817ea8cb010c22a808128c721bc45f87ea918b001c08d4843820201c2198c8c5108502a60548330a8c30d6c085433f8dee0e0419083e303d20cfaa2fc5cb0db950ee38583892875517638586410e41516e3449396a8b31c2ca1d545789961b72a2ac10500e1514e10282dca8a31c2c1c486ef0c8e1c82a21c6f72885513e1c08403061a10eaa26c3e908790cc618d8330a8971c343978770916f0c841f183790df60d02413c8b7104d230e46288c290830f0442054498dee1d5a1a2c321068950fe191943ea88f0c841bc8340a88b195c0fc54438caa1d52420c3750e060c6c37381cb0e320cbc0c2c841118106060c0835b0309510688f8465222950fe1fe83aa913f22dc44f48b98e161bd41bf87208fb31f6445c86bca87b16e42f9485b90b621064678840907f1ccc3ba4333907e0cca423c7d9108e0d1a9f2c34727ca2002a1dc6ef0e4150e636a8364a86f0c8c38687330db950d6190833e86870c841a15433820201d243cc8d710f10b66397877285af0b5c1ac82d8a86306ec135542f815a50b643387f991621fe219ec321067950ae1918731076150a638586f113ed2abe19183aa8bc71c2c55745dd8e1e082c2de85f08887177436185e2822b131c7d7410d822a0d3c086443f88860d2c21f5427953a2a4c3c38a98a84b1d243e5855b07121bcc3925423870e044c1af824ea8430d2c1ac824e98a32fac628878318a5507e089813d0221229643486250fab1f54452541d853e2afe019807a90cb22fc4324ab986b210ea273c70909cd2ad61c2872693fb1c2c1c4872693f727ec1ad877689b70e041c381ac89ab135436284da93f71c3427a86d30ee1094e10385f4849b09341a6825293ef0e2439249f393e627dc4fd84ff13f92ac61c58726955f0e2c39249f993f22ae455f84ff156927e64fc8ab70a062ac24fcc5090a2a2aba4f9d41b13f2140c4f9541b8a1214544f85419841e16e42f854178de21c7a9fac46d27e95056464882aa8270a4403d541182c2503e0218080a81b0084112806290671f54419540b90d220864488820a813126424d82dca80f4f4412e482d919620b2a02c0390105500e0219401856a020a9ffc08327a34f4441653fd80264fee13f807aa7f31a7c32f53f78052087423393f5807e018a9f9c2af04b94fc63778722a7df004c9f6c28d00f54fae014821f0b8a075a9f4c24500e54f9e46788ba90d72324435483f868e20fc9f2c8d7108d4f8e11b8072a7c3010c04153df847e01ca9eec5e716294f6e149865ea7b323243f353d781ee0d929eac8c9100901fe03f93d3900e4f4646587e8903b22fc40e53cf88121ccc1d753cd8706069408753cb841e17da9e4d3c9189a184c56753c98bf6180456a53c78bf617fc61145eb840e17c2119c24304660d920f2c5b50bd507760ee81e500352c8e38187071645) (ReplayFast.packedGroup 6 0x1f5443955d38e6209baae5c40f0ef1504e2ce9324908b00cca094827904e2112ae4c7490f9556c615593e0aad3007cab440f9820e03e41b25503aa061f6aa8fc293063113fe22984ff0a1602b2a7fc1b10f9d53d621b8318a9c30244a7f53258e92156a43ec1b103ad138e43e84e2a6470bcc0429321a7b220da98fc16b010907b637f81eca62b0404a7052c388d653d291dc2150625475e23f80709e8b122403b4e4ba63e3d140a58e4aa2b70d7c0c350cf8fe255da0f6c1ed286940b607795b09c97392c7a2923b2b95392e8168f4526464c7cae493210272547c8eb816b1e8a392c01595c32586433c8ad80910236202c3f695592aee0ad40219325093e4c52ae4cf452b92433ca8f91d70122058408d880b0fda0204021849d2629574615a8084ab9f08fc0fc55cbab96456aae6c00b04b9572e09c931eab8b0dbc38b559985724f8291dcf451c9600ac03d90cf2a3e475c25284a726424c94399880d10664c8c14f828d247609cc7a2802b2b860a34acc528b8122009caba87f327aa046a725d28b09424c5498f928b1c9612949904e4baa3e475c7258467219e00fc01395690fba201c7a295c90e670244ac644098e6610243b9528ba63e4a2c98a8e4b205a3d14ae295c98272456aae3c2b927ff4ffca0d55c5aa3e475c867809102c223243f4880728da1274990528b9c9640b4a8f91d7219e119cadb915b263e04e47a2523ba4764a2aae1c29900f514ae30b852aab8321bc43855bf8572501aadec03f003e11b49e395092ad156ee33995b991661fbaadbc01f007255a43ed93d92af513fe28984ff08a556d60b088c8ab6755f404255b18072560aad7c4df180d56b64258808a9ff010c0b087cf29fd56ae405800cab53017c194821503e5569e2c4855aab4b0ca40e955a386ca03fca6955a181b613e2a6fc23529bd567e08480fb06c95676244804900e201cc08480fb046a53541b2817d011554de1609536ab370df41a0418f831e02b2accd2c327e64a2aacbc1bb050e07daacac1010915564e02488caab230e3c08c54d5859a5352ac7c02f00924f8aa7ad3cf007e137ca7a41e183c2006aac6c1650235562e2ce855aab1303fca735587802e07e243ec84d10f956169e88084a99f11c4a67558382d61604ac0d5772aff064cabed48f0fd955d62639574a86700b4a19405780ae0d92abdc161010155e604880acaaef05ac040557581d202b2274c4e9098155ce0dd827d03ed55c60e085beaadf08949fa556d81de55ae01c8060aad3039c030556784d609bc102839d880a0b6a1cdc2ad010507f61cd839d03f902960d8827503a602943e855658fee2022ab1c74927e1558637a837f0e45541e0179506aabf137c228555d89be556e2f38c04857b0af4135555982da0212aabc731075d11462f38450a9e31c54a7855558dfe0d12aa9c1c10bbd55460f981f70bae0d02aa7c6a52a9b1d24330554b89be114aa0dc1b128355526a4f95478fce017aaa2c1bd0bda16faaa1c09b098153a6a748340aa83518c9f0523b836248eaa9fc28104d554f63a186dcaa7705b4040553990661feaa9bc281048a1a84189553580121152a99c8a900dd54c63a4865c858f0a4c163552f8e3616ac3e5552d8ef21f1aa95c7cb0f9254a63978778aa4f10243998778a8bf1744a2f551b8d06546aa92c5b90be1548e15693e0913f0ae4a024347913e0d1aa90c6930cbd547e7a28145263d22fe45f8660aa3b1a842ef551b8b82197aa8cc68d0cbd22fe350951685970b04a1442c7805e1a4c11b831305960c6416388bf27af040c9eb55178bbe198aa8ac86b10c1544e35095118ba6197aa87c405299554364468870aa17070436e550990d61f6aa83c23f00dd54162d594b6aa074f6404055018122046aa7fc7e90101501ea038086a9fb005403854fb83620972a7cc04f003553de135826d035e0e3c3e88809023d53d63ed886b08a553be0828076a9d7539c037549f80725002a3fc5ab0a9d51ce1228316a8370ae412e53e78122047a9e3c5e708a927ee22a88dd8ce6233e4598872919700bc11b806e919300e404048bfa9d601ba45ec2ad04bd22ee11f8074916305b4a368007010122a6118824106c9226e9ec80829133013ca77489789124f9a448c70728fd221e13a8f3c8ec71c344fd47098a46506a0f2c70703c9138e38484e28e2f1c0c38b47198e061c62272c70909c91c16382876290bf17f49e3432f86360cba42cc323293d20a642f88289007217c40147d790b21f5a41ac8591069208e42c8822901f216440747fd90b21ff23f8c8590fe112e646584b88f9f232c3e7481b9196206a43dc89710f5220e46788ba9103233c44d45b7912216da1fdc89107f521de44888dc90df22c444140cb917e032a3e8c8bf0fa1215e45f8880909722fc43747cd91921f32424c8c911511ffe46488868d7b22f435e45b7913216da25cc87709710fee42b83fa868f212c1a347d390920d1a065c7ff019500363e9800c8f9f1f3c00647d78fae00323e8c7d100191f363e6800ca8bb1c2ca39476187ee1d8216cc70d05b1513e1c4945ca87b1c3ca1e47ad8f5a513a558c70b1561505e3859416956b1c2c55a49f78e1627daa0cc70f2831094e38782528ee31c343b843b186460ec23bcc70d0ef11dce3868772875b0c8c1d647258e161c92390c70b0e411c7e385871e8eef)) (q (ReplayFast.packedGroup 6 0x5bb6b7291e2816b02d400d531da63a3d4a99ec0392aed436686c814b26794c7699e931d02964362b75c13926794d0e26388eca63b4c9c24d903b0072125424b931d2686119cabb87e72ad15ba6379871ea4770aac91d56df88ce57aaac0c7db27b20e6a9a6c6ad09654d2e25d84f2a5a306c4adf528f82d65602922c02b090e491403b92d100e149162438499269a00ac24d903b2ce609cc9a5824527f621143568073251e4914259803703620ae40d38497280e478c0b59342a6975b7c24b934301c2126c81d8037009e4c74b7491e32b0655dc99987e9267a0404403813921b21ccc8b052d1809e4c74b7491e3093640ec24c934d2ce6091411f92d1248a4d2c24b9342add3121c24d903b09324d3409e812d21b2458404896eb034e165c03c96e8add712649a684b3092e1ab4b74d34325a25b9e15a96a6adbf4b440158487093640ec24c934d00e608fcb6f56e5828a4cf2b71c49b20755b8623296e0adbf5b7c92256e1892a4c72b6fc2b52ce6125424b931d26864d2c8f1813d025a43648b096d981225a9a9a5c2b504e605acac2928f051a4d2aae2c1a12c69217624e84a30bdd0616b6c81852b891086395885d084102fe38080bf2b351c5e1ba8716adbb102c16e56db89a6156ab6cc6e7065d5b5e1bc86fb28695b563da838527e15b4e2068776ada31e0c382c72b0e09140e2818568ad9f174c32e56cda82a097aac2d58528355b2e3a19662ad930d7c16e517b82d645eab61c6f52d855b1e200843cad8b0dfc1a056c386fe1c929f2c37f0dea50d2078d3e501e15b060d881d2ad7f1a94b5ec74b0cc15aee2028aaea0b35aec7ee816520b15aee0b6816124095ae63a88660ad6f11dc25956b582720602b59c02d021d5ac6269854a908700b442156af841e0b6ab56d4030086518c9e356ab956227f403b56a98fe2224ab53c16d28da4f4cb0656a587ca10fab51c08526420bd219ac02f066a08ec0f954c584f65312b50c0710c9201ba1cfc1b127e509a61b294d5073e09a204ac095018e046ab4fc1b104c15a76a4f82b52d355a5e0b0841701ce5a5ab4dd32105e55a663ae9682ad2f0644b4ad57d11915a4e019829b00f523762f382af11b95a460488807023d5a3e1af8248ad1b0df419e5683ad06020ab45c04f00e55a261ca8260ad0f010c9e35653806201ea0c6c119031a0f220b3c27f2ca50106020816701015a160808076979b1e3c5e654bd801e52f2b41c7ef116619d2b40c873116619c2ab7c0212add237646e964cacff1884491567d805e55cab3dc673106b20d445a5679931a12c44cd56778b7217ba3fac0650fea02aab3ad50900c959ce015807aa7eb00fc23693f52a124f1ab38c049048208c4a40808aacdf20344198260ab670584ad98196acdb0dec19e566b867207cab34c22f037207cab33c2370631599614e964eacc7175c2e786dcacc3124c24a849087e70c741f9884cacbf05aca81416982d22322b2ec02b27f5596e1d0826cacb313742a556578b5204140d65655850e530aa8cc5d3053e5462b29c2c100f6004c13550cfabda010c8678874aca300ac144807aac9f06ec1d0826eac9b00fc22a564b860a03e40d6563b8ba61992a3fc0a1098116362c6932480af1c6ca3f405580aa015ab1cd63b2c71592624a9647892e13eab22c39515fd590e4638718ac8312140808550ac7f00fc2338060ac7b006400980c2ac77106c20c91ceac73477c20e92ccac6f4df42388e6cac6b0e0c21e48c1807e552a440c881118158ce2638980ab0f003cac35631865617141128a82a8c30e0ca30843cac5f058408c562d803207e2b15d58700dd58a6195895f8b8a257ab13c3b712b55896048946cac4700240e9562182da2322b0fc4df08c62fda3a7c7510e9e1762a2ec54528b958762078776ac373ff42e2906eac13081c039451789fa13d428b4aa7ac122aac3018aa6ac330a4c33055038072540c0314b0f99ae0cac6854b0595f63c4c13c8f2895f758645878afb076a2c12b0cd61915fe0ef4579561987720f0c578534f88ce4d3a51fce6b08e24dea068ca39147e142451b40cd81a2033400d494d928a25342238946ac2f176414385de91634f549ec88b0ac2b087c19581daac271a3c3305611903a2022b07c0390086367206bc0d70035225642d8894ac1b010c043560b88e6119472d55fd923a58244c54c23abfa308aae2c6e72b89582630e86071839581e302861b0c3e2b3ab02c71b0912153ab01c4651ea938e602180391c71580601c8062abff024438449f385ea4c849f04709aab214769e9946c8a2f27cc28885058a2e142c2828c2e8a2f30b428b8c348a2314743848511185557f6afe95ff0c3e184456455ffabfa2b5430c8c46abfb186c3108615158d57eea738074984757ecafe8c190c2e308aafec6130c3a306aafdcaa91556183c55255f9805601c2afbc04308a9036606c80cf00e157d626f8528abe700acae155f18eba15aaaf7c42d062957b626f95eb8086114aaf4d3d72a65579e01f8452abcb1fcc9ec95b4abc7119c73255e1841e17c2104c01b290a08241b246eb855e097a1b9c3fd299502a63758373078602a2210c78307e210821f6c3ed28f50ebe09183aeabbf577c5558aa70bfa2a92aefd5df0c2e182c60b55df983a180460d55dd8e5e1dd2aedc5e72ba957662e08624abaf1f5c43a55d58c4a) (q (ReplayFast.packedGroup 6 0x4f8433595f6b003089443e57ff89065f1abfec4832ff7164425957f98e6e0f42bfbc57d09655eb619097acafeb1df40c257f3885e0c52bf8c75b299a1e243c7899a9ce311cc738503b80de40ec03957ef86460c9413857ed8cd22d5a94bc4370d5e0c52716d29708e6119471652979c66119c94b57c9af9211c4233935cafd75fac237846526b95fae9cf846326cd5fa6bf497eb08de119472e57ebafd239dc2318e60afd311cc238846726bd5f9e00b801300e15f9637f959a8bdb17b4ab8567d846e59f263bcc7718ea0d92a3cc03928f156e6adc94ecafc709f413757e18b2e12cabefc4832ded5f7607e8078afb71b4c26b57d98e161c343e457d78d5e5f562d684b2afa7121c25957d18fd6212caf657cf89025a2abe6c71b0ca55f2e32986510b721782a2bc4d128ad5f2673984631cbd5f1e35497c58b4e12cabe1c71b0d52194aa5bc5a7296d16de0db85b6adb7166cb6d57558b025d52be0c04927bd5efe1ca96ccaf7b4e9c2e29266af7712249ef57b98b3a1542bdbc15d01155ed611493f4af67160c20e81988b27164c2779604af63083c2fa5433842a50cabd7c10109a61542bd6c37906c94f7e01793de947f28fc23784731cc9458601791608dd70e543755315a62a5eae7b697a9828a4e1aa4bc5ab292d5e9e015848922c15e962f38624af4706ec13843dd84e209ac1ee82a8af4302fc1f6855aaf3f00bc0819720af3b0814125579b87fe10eabccc70b0a9d5e26385854ca62b4c547b6978925cd528e073832b29455e26bc491fcaf2f025c00d579588324802bc9c16503215e46bbc94ada95a5d4abc4ce6d094a5e22bc7d3f3291a2272bc4d789271d5e360a590e8af17201c3999786af135e24874814b270d5e260739387029e392c20b94af2f0f04e48b954af82ca52bc399578581de039c870411f871e047abc1c4c72af15e06074819aaeff25e44d7977d88061ddabbac4cd2ee95dee0b2856aaef30e54b925777898e480abbac09b09d144d63999134aee70cac0e95771837a16fabb7c39502395db620b889caed70abcb9f47478e8e156abb4c41d0eba1e8a44ec2af04ee0bd2448c883113a224298acd6d262a4b9a45dc02f091222ea98acf6d094247f498a937d094a4e3c9c3814b027243a48b9976782ca4a2a98ac02b1ad60124bb384a72ed2122403884a526295da69cb925d26ae110c9c986b5043e171434385e71886094c5635767a3fa129c9cb84a5271e4e1c015814f027201ec7259173050a5d0494f576586b60d7c16a576388020f9421c5761855e2542bafc3c303095d7604e801aaeb70c8419281f8aeb3150c29e855a87d7078c1bd83eb06795d5e2f3973c89c30c8419286c70db217640fc40e3847608bc1b240cb811e011407184e1019550ce2449432aeab137c2b4566b837659aa093c01b012e535206ac0d5024d59ae141966aaea70594a525751835e07e2b9fc2772e7d5d0e017823b2e85578e00c81f2a62b4c5403d534fa69e578c72d485381561fdc429574f855e19d2ba6d35708ce39b2acec00b01614c560708049262a56748fe938f24ba43a48b9802901221ccc40487f701560cac9c3974b829e392aba4c8192e8f4f543995745883a160c0cb559d805604dcace82a4ae870cdc0f9480581ce1ccc0488804ae8309dc1ca86eb29ba5c922b4c1650ad15cfe20b839505ea5b3441b573d855e19cab9dc4010871049e20381270305582eb05935508ce39aab01d6031ed55ce620d8196ae6f01240179484ae6b100418a41e183e207820abc1f5116e0c6204cc15b0132055ab99d25729f64a6a6b9c2c902ee022a670cce1098e35cab98c2970ea21992acac2810cbd534e024802d29a65654039572f852e5ae2b96c1012b255cae6ed8df30e6639a2b94c6a12c755c9e01f9704ae4b059408e5723858209b29f4c049005a4fa2b90c23b00dd5c7e137950f04d5026604c8128ae3b1bfca1a571b8d821b442ef571982f608cab8bc313062a0e04127571584de5954aa95713ac6a0c62b88c5e72e1f1a143ae8c4eae1b20740ec40f581ea534ab85c6850eba26bab0ac0cf021d10863c18420ac0f0094b0a558585725612abac0272ae9533e01194ce86df121c9f4418586de06129a7c471269d578e23195e2954f581c553451181c21442b6bc2932a253d4e1438f52ab8b1004ae25669805e59a2b68c3f12da1593e141964e9123180444843e387c65b5aa2ec7b328b90fb637d83eca89f1bc4a275709a7a604824dac9b312fe1e4c4da5707885a0c62a74d4e903e95c1623293c6ae07013c23d9332ae030ae40b59584adff0ffc16d56fd855650a2b7dc23f00ed5be63ff856aa62b00b498a56f78b5212cab7ac6ff0bb117ae2dc86310bd559ae01a966aade71a8c33056ed8fee2052006c7f900195bae07380aaadcb2064a0a8260adc70a8403d5495800e204c3ef80aca8ab160426f8568a7c700b4a4a5333805e4f8a993c02d00924c527a9c02f047e06ec2e981f69cb339647a9531d8e461b0c37892458bee193a8b0c04928a943660bb94dea07704142454e59a1b240ec98e8e59264e121499996eb22c25bb494581612dc5478e0748192a0775b9472591e3248a5bac8b0849b2076058448396e1892e0602922d2451c954d1e04882b50e11491698e8e59248a5b849a356f18bce0ae45a856ef903a20ba98ecf53263a) (ReplayFast.packedGroup 6 0x37e02480470d42037c162808b033e51ca06fd5f3193e011cb839537005257cc06f8ebd1e3e0b247b28e4b1dae06c4263832b072a0244058853daa72098206fd537009235cc0b780df020603dc9eb86c9064e617206fc04902de022c06f8078865b00bcc0542fb9e3a09e47a142c99e3e09e472540f5900e22242b54047abe6126c07a832d29a6011c11b8f08808f03d424d832d29a60124af984a50942011c13984a703860bec24d94d304620904024802d290a5e5c164973501150cb607a849b008e09cc12286a11a0a0c4a07ac0f50942129c1968253094a126c02382732be601247b38f6b1ede3d542f3853d05f71a0c35283032f6e0bea29ecf691ede19843a48f7128965c3a196c49b2be60cb47b3853d1e110cb607a84a709420cb416285f505920b04af9849b094a011c7b58f6f1eaa3da478f85e704f2392cc0687771ee21d744d4432dabe6126c25080f5094a011c1398049094e022c189815d0d061a9417dcf6b1de23dbc7aa8f691ee2179c3ae8583115e19c207ac49b0942011c13984a7048a1a84c0d8b210626172c16293cb01ea1a8412295f308c2603c03b86512a66616207ac157093657cc1968f66819f5ae43a4843c808f126c023804901ea4c9ca698231019e0b2417d40cfabe6129c02393e901ea4c9cb96810129a60854024808b1ece05742529863026a033c140953f2e460704c3084072b8b617c33140cf9ede3dac7788f091ed23c7c7b885c5005206c42c180ce81eb57cc02393e91a0a03d29f4c4a108c24fa4b014d05809200b4a4295f3058a0b2417d8c9f1a090bee0169485046e090412282fb06065e5a07ad5f32b8a03d47b355c58092022c023802d094257cc25394d3091603647b784a509f2129c129955d89163dac7b28f692aba3d5207ac0490116129402382450d4203d459081350305563e0148f08808f126caf980471ecd54ce64d959e808f54cc02384612b1e57cc2508ebd1e12580ca9b86a11e3e5cbcb1a81b108c2091403b80e10d425cbc013804901160c5cae294132f9a130c2e08e4b0656076405995a38ff2207aa99c0472be612847b28d8788c63d52023c49b008d16de2e285b6910b131c2e2844a808f57cc7b380470a7b2214ac795930a7a0a4c11b975928261d441f681f50caa2c84b89488582ae61acac74047abe6129c02382c1094254dc140953f0bba3dac7b78f550bce24e2067cd8703ad02763ae8f16808f57cc7848f1f0362326c64f84a71ede3af40238049094212947aa8f69065a3dac2e285b71eca221404582c50592033cacf8011013a54ca442c0272be6129c7b78ef102ba04ec725832b03b220846c388690b0622142254d87903220843ff88690ad6112c3ae888589861ff6a098f708b6f009c26384df30b6112a196d5f3094a3da42508f551e123af477882450d425cbc725832b065a3d9424480772d1a2572196c02701d2131c26f85810166088e29487fd1109033e1649865027621641d6971b2e620bfc3314047abe63c2406784a5094257cc25380291dae3dac64c8ef11d7a3c7c7b78c9d1eaa3da42e280910362179c0b28733101a202441088330b6e219406587d110fa0764130844b008e088c19684c503f92c7eb468076819f12942508049048a1a84b978b21163e1224b1a8077019e022a590c0490592022c2008316963f57cc2528f651dae3bc475e97671ed1296e58f8a5b0c162c826c2c0491ae6564c017980b27ad13ce6c28d8706c90e36352843705fb16aca9581590a764c9206fc2c5048a012403780110d425c1ca9b848102ae35cc252816f30ca617442c86d30d82198432e84f3068a0bf431f80df071a1b22682c0f52b45340e6818d0506c961ae250848aaf2f197c33086f70bbe1b2c2dd979706c9603614b980cb0d31674c33c7490f8d61960448128aeef5ddc84657f3852e1a94bf9586389a6504a067c0cf0305617e398985eb0c3177c37f86fd2c79617e1ef94ca861f012404581a1061d6176094812f07596036352980cb0b721844358450b0b30c64b6a8660a8734df48b9978321d11b263649438ac6b0914350980f00ee129c16282c929b2567c38d85450a7e1b64b1a93cb0632193c32d855ab0af0e0c08758558dae177a2fdc5fb2bed614e01c9568b0a3131c87f5447846e00bc0dd94472cf9613e26393a0b09b132c260584b909620bac24c84929d9611e1a2892eb08b1a9cc18c59b3061610e1af834d021d51763508313303619842e5945d30834f2c328583fa82a53ea0abc29302ad60f6003954a841308241068364b077120c259583981d6131c4f4405d83a6001c02e80aa82af1a8411c85d302ae5ca2c1bc31130570d34c1558358b3612cac19c04f08f64f8ac18c485096560be0038118aba7574cb8f582d82c25dbac15c34b05b960a61b082dcae0f091435082972e0d5a260d89688b04f05947e25731ab2a5cc442c865cb04b1794328531d8966603c2d08499263a5362c11c1bf04e160863539594b03f1704aca581d8e7e1b72c0dc6a10cbd60660b695f0957b2af4561878d1525605e3a88662ab1300b4039958900ed60561c58545021d604eab087230de207e2b42c4892d09604624293328847108ca73580f8e1e1c2c32857cd89125f32c06c42f0631534e25094d2b0170c8419281f2b0131abcbe25807890a5a12b45c47b2d1560161558084b007)))) (q (q (ReplayFast.packedGroup 6 0x9e449741b384f2520a065c2992a9d023ea7781b329de31bc11581b7019653bc073801f011e495a115d4ef18de06dc073801f2476053c72580cb29de059c09c822b011f023ca588d688457489492d912d2e4e0e54b48886c836f53bc8ce8cff011d06d60d88396819753bc06581b399ba023c84f40cba9de032c2338c6e819753bc065815fa4ae358c04740cba476053c72585f929de059c637815f05321a8409c81b3094a032a0d9c1b30721032e073803f004e0b7c9128d151a2244b492c8091072a1ccc0b28805101a202426484c528ea1fdc06587d100ca02ac0da81b7042a0dac11583130632209415584130fb2211c3af83fa98df011c70f8c6f011d057ea77923b24ba35b40af54ef908a48ee0238ef11b3e3af491d95bd1ed548ee1e58d2badae3db24dfc0a130991f5e35282208c4f1a94a984449814213a21e5cf09193e023a1b3c2ab0c860c4a110c7490cc903d60b280f50e65086626f88c10eba07f6438888d0acd023e047836702be00c40c6d5c3270d057e1b391f706ce063401f846702ce00a49c3829900f6003c1e5813722da438c6b08d5d2536039c04881b10f9a1f443eb87db0fe6202443a8065015a4f9ca80964d0432088426484c502be07f21e5c0291c96055494d81b104f2438c6af80e7065652c49c286a129de48ec15587fb2e6602cc41784492e190d9e0c6803f02ce00a40a5814f1c960d9c84491b1036209e409c9117072f02441ca87d1105e5a7a1b3c14f1c96052c0c6816706ce0a6409c8391036642c413c83952d3e0c7e418880b2ef2072625290e4836700fc233802901ce0caca51809103921fcc3fc87f502f64f5443588670432088418f81b103664f9ca8095e7089634ac1cc815f07e6132425b86bc872300fc233802920fe44fc073832b036209e4a5891710d4248ec3f187fb00ca02cc10a844906260764155983f10310d9e0a78e4b0296063401f8167005243a494f80e7036205ec0489786859309e4b4441c981ce0cac04887f5039205ea0c6c167008e38247368e2f053201ec0188ddb1cce053c09c8e4b1be609e41958091072a5a7c41788310fee202c42a818d0a79023e7b3808f2a66033c7b682332e5e1a0c7b582b788ce17142f382252baa5c9a067cf6d1de2119c014844d008e033c2478f6b0b8a179c1129727296221cc07080ef0faa3d94312862709a61a1438997b91ee1033e72580cf1e3e0b2409a8ed7072a5a7c418880b2e4a05f62528f68811f3d9ca998f6d011e05f477842338d425cba0bec0291d7a039ca58972f0d423daa047cef11c9600fc2338029079606c413c8ebd1932327464d80e7065652c47b5817b01223b5c0be81d91032207ca0a886b0ff25a7ca7d964d01660e3c1c88397056e17a4264808e82fb0cac01485c70b8611240be9539016505f619582792d3e53ec1c78391072e0adc047417b801a14f2047c047011a024c0478129110605ec0be87d304660d9c110833d021626fa1e5ce4b007e119c0148ebd1e3e039c1958d05050252c41c78f6b0d42198439b87492ad23dc43ee841b10a20f2aa99c0471b3d53be18a831301161004b8c523b8362208441981d3247653ea121c02129dd033e35082c11a0a0a0418a83fd0626198412180cea9df08949fa54d38016098aa58c46d007e0894b3a93c6a8731bec1a246738ce622ac456882d109654d412e53e9900e54026c2c75d0afe15b626f856c9a0b0a04b9148a7872a59bcbbc48238c4a208c4534ce9a9ba4f9a647c32b1745224e2ab8660901f203c44941fd8bd207f25cfcf6306561c545cf45b788d216da643c6850ce52f16234955e964359eca7d46138c26074a2dbc4df28aa54342284569a9f6179cb3d453d804a0cac05540d381a613e21c6cc150ec6300a187c39505fb06c413c966f27cd090619581d88463160412040478936011c118814b05f9090626f81650ad222244458807109660f408d404789360904023830f108a49721a1d4dd02310c3e0238f6c8483126c1188241028a0bf60239386858b33a467383648483126c12082310056059c0148047094a01ec139829521d247f494f9393271e392c9c381b10b8a0cac09c81d92e9245ca120c23100560124122806f01c252a424481670052011c03d929f270e09cc14a81b10272392c8b99439072a14f2118c04709363db206fc0df1eba11bc7ab40df88ca118c7bb4047808e037c24d95f31e12327cac9823705263614162830e81bf126c02395f301be05047b340dfabe6129c7b780df0462090402395f305fa04147b38c9f1936167cb389481060206b217ec0df048a128425295f32c063dac75e8f651ed216dc7aa4213a96220ba06fd5f3094e3dbc02381c301be225c25080492076004400986c9164253bc6b984a52be6129c1c6834d058a084c17e85ef2cee1ddc36183431ece3dac75e8f691ee2051c2e2875d1c960cac5d2438d808e070c06f88970942012481d801100261b2459094ef1ae61294af984a70bea3d9c7b58f1f1eaa3da476b81470bce2abc1c68e4b0eee3dc41ca875d17892c860248d7302de022c094985d2e361cc433182ff0cb922be6438c8506c90bf635284372fe60bf206fd5f3094e3dbc2508049008e037c2458077115e0b140ce808a915f128402380df094a122c03b80f709f257ccb0184a70bea5572364c2c12a7d15ae6478c8d06c9) (ReplayFast.packedGroup 6 0x5824980572988c657b2989d30126264564b04c1391e814c4e04896090fe63d04404884b01224c040a291d3092a55d496e92f7090a126c2cd90290966010c24c93132e0a4c34988c69f26215826a36849b2051575e34f97deab9f1344ad3559f803204a2aafc07700e60134acf55298da21b4c27d835f0bed52de31b8252a9630c841bd8364834710040d18186a84b1034a9453498f4e512a9a2c3a904e12e4623584df17214ce601f95d7118131563c4878d15a931465f88c5118aa2fba997c0e72ad54c6e10e82291e212fc63ad8bf0a4db1e24936408f8316023a966c483296d4a3624197c2900b067cbb14511803e2012282c5110a090e7e13a839ea48300bcae751df83765f8a86bc2932e5140de10896089e9f5f64a1247f5803e1fd2165d7270bce0b2a72ace4b09364cbc725903721ae11842418477268a4c6c72a92cd2d5a4a3272ad037265e392c86b84851caa557c8ef8f4f0046120c9a28461108a4904112965f29614a3624c9348a2bf2d74b698c3aa1af3d3c81b8e4b2f3a4c6cbe38c352fe6395499c81390296457c86b809109325a9c9a482b9056a4a34b2e92ccafe75f1c61a8043265e392c01184672fe6477c0b5957728f21fac07080e71096435caf584dd26725ac62cd96b0afe7051499c57d585725b62be3c4971c955e7624a8e4a918311ac460555daaba0e7aa7ec4692d594cbe7a79339265e392ca7e979caf730584a3c579d893640daaafd339028a3d3aaadc49b1c9553f60a2814b0272477c86b915f298f058494554b1892e30d29f4c02129614d36234955aa6830ae4b53533f81ce5e5a99ac47f10854cae23c934ca633013c9ef51dd89125bea8aed41d2b2530d661a8e4aa1ab574c33150338d0e557a7a5c41d1cb130d699a8f4b186a05148ee4e518376574a61acc3502963d2a61acc3522ba435424d903302c23944945932aa5934fa43f44e51986a126c819818b0302435461a915d1ca2166c0b0818b093212549a093192822010c3f5884b2e0a4cfc25997c70d5a396421f92c9083a2412a61d4c70fd9394623084852b6e394261ac1391e9530be2df86dc985b121c35497d48a3f0044a7e45198506530a289c4c721b9143681f846520b5140628985010a3230d2107d3cb041e1b641b245078a1a141c5fb851f1859141e283850917fd30ae008801500e52fe600b801300e514366158bf90a1a30bab66c4c71d815a6e16b840504dd49ce62a8c5118af315462b4bf197e2314462a927297e31e143c6877f17e1315e3cb8c5698ab1e743c48c54a4e71e143be8bec98ab1e4c62a526d8efa1e1c5ee44f586ae1b6c27a5161820a12142d4807722c20d3c1c485510a9e496e25d9648a49f3e448d2c5c51e2545869368105090a01dc2d484b30606081492791a522c2496a936c105090a01dc2d484b306060814927869709360b6a92dc49905b5493e1ff840b2cad478eb4d8082a34b0c0cbce50a7855a34d41cd4ffb8b02478a788cf111ff646940a2926c9ff749b4788925b2d9a49cc24d8ffb092a493c02195770fd2201c85357b788ce55a2bcbc16b28f15d7e235803f11825426a8494e4aa1b160c3ae890d2c3a267aa2ad54b2a1a515289ad71d0cb9429eb669273028a052c09c91a5226a429abacc2b505e95d26b8d865cae6b20f417a5733ae120212b66c49724b5590e03d80132e3d584e150874b2c25213e01596e28a4b0e54b66884f07910fce10585bd0be5049e0dd8126818f031c29283f32c8522463c9975e904f0cbc413822c8c6718cc38f87270d860d342f847078c72505a2dac7070b6a2242b98d7312e662f6c3c68c3eae671e2c3d08bf2ae631e743cd878517bd5cb63be897cae475fc44cf571988ca5ab2b89c7492c255c366078a3d0ac6309a492c92512360b9448a569f9ada348caf98c66a7a34f44a7d56918f3a0612b40c2930472174c0fa567b86aa0d24128966f195d59d600493eaace3089410f8c68acdf0c941908033053e07cab1ac2b91a45573e19283210ba6573aaeac10509125412ae6c39515e1564e02393148ad709d42b5405d80120172aafd3f32abb0abca46d48d05e5332e07388e0990b31fc0b08c84997f332c15782b5197d54de3bc87c0a643354c10f8d0e9a6b4c841774ccb99960ab469a553580720e6aa99c35506a60d241ab856b04ee324aa95c28b29dd535e14e85d329ad544e01586d90d8e0c94190829b03f607cc11f85d8a9f3010ca034d2584f609d469254ef864a0c8c137548386460c8491dc95b12ca0ef44be4d6d864a0c8c6b64b7d87860ee45be4d6d851a09ba6b4c81d03a534561918327025134460d88241804a0902412c02b104932160ae8323064e04a46424cff85260cb266ec395141931be1928323050209ba196c2370659276e07380ef19bd2096192832729f1027604e8f0e8fb3104ca95475f9022064a262d5cd01590fee27589be879711f47b2415f8eba276a067c15f1de2023e0478047019e0f2c0a58e668797033ca99439784a659dc2ee81f68723179cb93868505971d74b4040cf8596023c01895c302ce033c94f42cb8796033c7b682cb1e3d033e04780cf0292033c047822b829a3d9a067c0cf02bf2114047814b02bd033e7b3822b019e023a115ce4b0456023c09a8ed7072a05f47b697251012212cb9395131ed508ae0478f6d0526033e0678f08836f)) (q (ReplayFast.packedGroup 6 0x478a169d49500fa0b7c36c92dd06aa249c41285f30d8e0d4c1a486910d3259cc39085d9297a092c6868289029e0b4c68c891512420ab46984d199afe087c68c4d0d85be0d241aa824b0d8e1c8436a835308761d546a58921043e521c9608d0ca97b1b1c16f86d506a60d24a89843b0eaa39549608d889a970b7c1a483530876360c9608d4aa92b249ca4a8691094e3322a4ac02b198a0124a4254879b06087c6905483805e1382a22c6931a75249e65986911935248e1928321042a087c689802f288a07ca490c927124617f4490547b98da1a4463c4c77a6360d541a9834906ae31dc10f8c64a79300ccbad52dd8d1a1a5c6b552cf864a0c8c1558271198a0ab4694496b92c60ed44b552c18832520a8ebc6ad307547063538660988f0c3431e844106b2092a622d60b1239310ea8e85e08d7f043c35f811298333c3479b82751e452b9e2018774837300bc0dc4ac5a7b21fca547c40107fe0fb24a6c1bf04dd25063ae8a16923f3cd42318f3092172a3c12c8a78916f2b9c570844715c502ee1f080ba837308bc0dc433b805e52f403940bb86760df405d835918851c1617189408a6b158c1fc870487db012404540bb867602fc29a81a507da02ec21f958b279908b61ba81ff04591bfe30e87168a6b0cec29a81a5087d14d629a8321188e0d74a4380bb02a9150e79e82771e5114d662384011832470405f837d034a0fb4a3d80bb116e043c36186f50dfe5a3401785430ab62b148eb891f0ab600bc29a804f08fe01ca29ac90b090a14d42bd85652705247e4cb8485091214d42bd856527191efe13b82ad14122bbc2b18ae48a87470419d8c45116e0df405d81a5021e5a34bd1947b0dfe02fc01786f5087e0fb43df85430b3a1974562894d23ae248448f84471239475e0f1807a929b08543298c2329524c244a692af055a41924cbcc2b0251242e2fc85f30c3115962b289971222157c48549978ac2158c4cb4c4786fa0cec6214c4586760df41ff8c43834a10e22dec5bd0bba11f42fb4c1b8802060a56ac3ff041a5eb2567c497093a123a19dc33b01762114b4648b786fa2b3a19dc0bb067602fc1be88b7034a043c2a1855b02b506e60dc81f6932b37cc1ca8e2e91533bf40678eee86770cec8eb46bf9152562219dc32106fa4704a3d86bf0dfe0cec0d293cd021608dc017955f18564ccc20094bd0522217a2b2c99f132a15944864acd8e161c343e04aa78ba6194a310cad52bfa2a9c30486211599306638684032f592b56afe8aa7189a183456a4acf834a2b3a60bc37d159f02ec0854ac58176056a42fc12902a1186e4c6861712391866aef861b0bfe186430a8ace8c37186c304860d1591186e56286211889181642f8c170c0a310c30d8c448c0b18243028c46982f306c60b86031831217e42f89890c2218546264a1fa5ba4f246238a1f188947068e091d781765a328e0c3fd06fa069421c837d28f602ec36086ff021659f41d6475990b21cc4a14875883c31cc41b940bd83c25c7205ac0bd016942ee38d8650a02f04147a24c05889a179c26f84690bea034c6024f2f809e04148eb41fd9e5e07f4c3091c09c6f0414027847f2bf107f6725979d2582126c80b90bb1c6e07f472a50bbaf3a4b0423390ba8ebf0584458875e83fb07f496752cb90ae14a2963c16b2b0652547fd527d88c6433a915c023258542ee85d92c683fb010c96584870d3e12cc24b857d186a3cbca0e967303fa48ac139828d238249f4c2cc16b25a14b2e02192cb1e5e5074b39922b04e60a3493e97053096506a0fecc2d2fbe3964962875d08c607f285dcf2f0046016c24b8c35092a4b04c2c92c325964b14241985b25864b1499e816b0fd651e442580e101ce579c85d986589ba5ac2c30c145258d616e24d9016b0b338dc72a985910ea1f94ab7941d24556166b9392cf89324b3ac26c71f282e1bbc32e41fd89be07f4af6583f82d65742c1ec2b92d05607641f8680b01b0b0c13658018dfa177a2dcc5b90bbd5a1611f9684afe71a74be657e38d465adab44c4df0afe149a8bdc69d2d11416610282da9f8f416488c917b1f8d5a2632f86610ba2172cc0e41db8042017a0eac1db000a0752b04d60925f6087473f5609843e089471f48a78062570c9fd814b0266582409e807b2422211445352ebaef220344199688914f09cc95884950936125c24c88a7001606c489b92791ffa49449a09274914f126c24b92eb2f86229c0b0906caf87462c0b58fcca5d7125424d84992f8645a48c992eb1f995f0e24d849709320e544539275277e41b408e94dd28355d8e15c816d280d582601895c32a2b052472a54f9839e01929e8c34f06b610f2989c3850e494c460109800a57b4af490e530d8cde4f02983c4952fd14c06b3084b2a3a71b048e952f782d605947df4a1f8c0e2b2250dc2b9143e286c3348a1ca5d70ae4a7c52dda5ba4bac56385fd15994bae30b860b18854b7630e86030c1e2b1295ec5c5234d474e36885e0a32339648c88395257943361ac834b04913d06156839b04ea4f4246ec68711b9391e72390cd1e82052c98050298096537a723d301260e391c975902908e2119c23992f725ba4c342cd93112d6d4566a8a844aa0534c047a093071c8e4c4c814960922b256dc0a291d2a627126c9755307a5d64c4c24b9306a6274c4c9ea849b20525824b129158ac13) (q (ReplayFast.packedGroup 6 0x35fc6aa85e70e2e0ae4699827f19651c5e5a28b6d0f122da2374c3490d8e1c845388b4316c62d945b087890c16360a358c29b0152326c2fed5f31ad50a6e2fe829b193517f605486a719660a6e054829b0d421ab46b5429b85a6522c05486d90d8e0d541a485fd0e421ba40e18c43049e0a6c35382991ace171452d429b86aa0d2437481c3049e1b1c2fe872106a61b541698773291602a43588d7f0b8a186452d84b106160a5430a8d890eaa089414d46e9815218e4373c8451a3918e63538617a83a344a30acc6d0d4e31e22fec0a90d5e1a946b5437185a635bc16980a90d4e248a14dd42715b21e0c3c98799187d07fe3ae8583149502a60ff849b015107fe0ff8d4503fe0b4c1aa835305b602a436a86c706921a7c35197ef2916350c3b98e470e4218dc31c41ff86aa0d4c16982db01521b54363834906ae0dc40ff85f9053617f427986a30ee61c8431c8d8a8bfb0b4c054861506e207fc2fe849505360d541a982db0dce32542fc86c70692179c5398ae9043e1ba435186570e422d8430b8b688dd317e4a418d1c8dcf0b4c1b881ff05360d541a982db0dce02a41b8849503fe17e430a835506a60b4c16d86d51aaa1a8cbf7966f0ee635646938d0f26422482373c5e7129d0a6e1aa835305b60a6a2fec37103fe17e430a835506a60b4c16d80a90daa1b1c1a486e71992317435197ef04521dcc3908ccd0c6e29e42fe8a7509621e1c53746e786e207fc30a835506a60b4c16d86e704525fbc31b89148dcf0dc40ff85f906aa0d4c16982db01521b54363834918f631e415a86a30ee61c8463e86398bfa12c41bac94b12a61e1c4ab437181520b4c1aa86d9092a17da0ffc0a903fe1aa43518d7e83ff02a40ff8cc70d3e33220ffc35305a60d5416d81ff05375fbc65f41ff83fe02a414d8c750d3e31e214dc1ff0c2a02a434183750d3e0dc417a82f3043a34746c48cb3083200cc72a829b30150dd601c82d30d06360435986b72cf631da1b8c039113620da0ffc35506a60b4c16d80a9064a0c8c24a81ff06e209c41ba44e18d8e0d242a2872286eb02a434f84951aaa0b4c31b83530152121c1aa82db092a1b6c1ab8945129e113cb23894886e30d541a982d305b636046638d531e225fbc698822d873e20cc3f7940283ff02a402d861505a600bc396980b0cae1ba427081c306aa0d4c16d86d50d8e0d2419183210d5218e421d875503fe08b45348b29166a2d145a4836b0dda1c5a116c32306420dd41b8873d16662cec5b88b6b076a1b9c116473d86e20c8c190873d16d22ce4598820107721bb4413473d86460c843c988911cb20ee4593437594ca29d44488a7683ff07fc17083311a9a0ad466141ff86a61b543b98323064207fc5f98b8d17ea2eec5f48a9d06ea1b8438bc3bd045b080441341ff8e7a25f40ff8323064208b45c58bb906d61bb41de8826845b1b84116877d1052231c38b473d86460c8453e8a8915322a6c1de97f48dd31854396802f3016195c14d8cb28c6f32fc6a396351981185605482d30c6e0d241aa88b7092a092c10a835305b61a0c36383230e7a1a8cb2a946f124e1ba45338cbf0bfb18545368ae116aa195c2fe8b4e94db17fc3048aed0cae2d8a30acb5115d22da432b861516c1299e1aa835305b6351c6608d391a461194b784927869222dc1aa824b04a200bc035c06b29091cf634182d30e7a02a2491c35506a60d241ab84f28dd3350c6c08cc70dd2354a45bc68301521a7c169873d86aa0d2424a8353042a0d5c6a284f319921ba46aa40a98e7a02a231bc637291502a669d82d31ade02a410a8683198a0ad48f18039008631b46a7882519351cf6054835506921cf41248c9b283a4c52396c02f2eb502a669d80a90e5a31b410e8d13193650746b5472d8e5a331439ec049193600aca42472d85a602a469d873d1ade1cb41aa835300fa0ad416d8d5f1ad60b4c6b786830d3a4904bf78d711a2634a40d893f3105e20b440e88ab29da19d46b289230986131c6ad84892b4e195432c88b692475fbc69481b101461b1c36d83211246073c56e8b2b0cb2135c59985890f022cb2491c2411c96053c64d472d99b61cb46af473d8d6a248c6b3472d8296326a054cd3b015235aa374c0430d6f0ad48f1454786460c8453e83bd151102a61698d6f0d6e1a746b380a91a5235b464d433186460c84546832306420ee41e18a7a81530b4c34e948b0ef61b1c1aa835306920c8c1908255055e0b545328a6714a229cc32c865714ee29c437483bd0e5a17fc2fe873d14d629d446887bb0e4a151c29d833114d226f40548a6c8d6f0b4c36a835506a60d243b986b71ade34ec6b8892705aa34a4157892114a2344c14e843b1a96392a493cd711a760d4c1a48323064254aca77843b1c96196420c8a7d15120ef454d492185a61a0c1aa835304aa0abc1cf82d514a229e4a0a8659106e29dc3c182f085a71b64363835506924b7449382d31a321a4c348868f1ada51eca0e82511a761c846948d6718ee344c24f85f31a9e55bc3ee881b262217044904d1985a6249c96e8d6b1afe1a6c34c8d451a32355424a8d6a9a9710645344d198db20d5422685f306921b1c39082511a324f2463b89209a331b1c36c85d885a70b4c68c869b0d22351268cc2d3288a35aa169c927104a4b74341949500fa0b4c6b58d671a9e4b3c4918d0d8086) (ReplayFast.packedGroup 6 0x31cc62e97df18c6061c0b58c6701521b6436a835506a6125424c94090bee31ec3bc8a1a87df029c03586d90d8e0fbc2ef884518b10fbe0358c79014e31641f3c0a9065b0a6432f41a393b603ac6684099806a07ca035c09900d6326a04cc44100d7029c0358c6f2cba32ca035c3e70cce0fbca4586d90d8e0cb42ef80a7015201ac0368605034501b605486c706921c84be2872480d70264036806a81330f9c33383ef29161b64363832d0bbe029c0548349013212143928a1f034732bcaf98d7e8133029c1a983e70cce0d5402382dd01520c4c18b83ef29161b64363832d0bbe0d24259807703560264390843d0c0a0a546574099814e02a425981ab008e0d241ab8323085e5f142ca85a1021e068c453809887df0cb405383e70cce02a41aa83530d9e121c12284b1096601dc637849528121384a6c432d814e0f9c333804701520d541a986cf2e060cb411b83ef04fa121ca6c82dd096601dc270c3170f7a1382258c6d90d8e178405383e70cce02a41a48357090e0914be584b1096601dc27085a70b5a5aca258c0a90db20d5424382452d1649121f3c3e7193611062fe80a687cf12641f343ef814e33fc11b948287cf029c1aa835306920d5c65a95f309e50866235821886e35a540c943318a7614dc3e5430b8bce4fd44d3861d1349073e3ae80f4814f029c6858d45283a3242053c0a7039e2094648429b890e5f820e7c29b0fd2073c69c8d3b0936351c1aa835319820b6cacc830a85370a6c660849b1a750a6e41681cf1a8e0a6c139835506a601f4a0d82db06175fbc69141cf893234ea053cd3b0616350c1aa81c306920924634829b0662029c6a284950daa0d4c24b84990ef2351c6a080a90db20d541a486cf1a7217dca6c84670c9e1c6c32d8e470eba30a461387970f2a2f4460a85a90881071e5f8927317e9029e05384951a71029e1ab86db089a13dc69e8c6908d60cc4010835503860d241248321092e35044608b9109be21b45508863038e073c99c844b1a7e029c1b88cd686630c2c6a18483066218fc36383490e4602a469f95311a890cc61ab86db0616350c23c848309ee34e42308c6900420cc46348d3d1a7e168c2c58cf925863502198cc69007e34f436386db092e350446088750fca34fc19884d706e3052c64843318a0a0182185c1c30db21b1c2fc85df0b8a59c42fc835503860d2412480a906a60c8c1908a8b1506351469d830b1a4654ac32e8d37076a2a5421d87b5143e1264a45430b9a8a59c4054835503860d2412485f90536095418582a30cba02a456386c706921d2c1f387211c8e2a543ce8ac886170c84541832315160a6c0e182a11a6e0e54587813319dd0bfe05486d90d8e0b4e2ef865e853753bc691829b04f232440fe814f1a7d0a6e69d94ef09320d541a982d5093618dc49640a9853602a46a2829b05a602a46a1869f1a7502a616980a904e60c2ca7782ff04ea34c434f8d2885ff0c2c17f82d31e221a7c689430b85fe0b4c14d80a904e61b54363835306920c8c1908d6b1afe347465986a904f639540a781430ea611041f742ff85fe5074185869f19350c2e1698cae85ff0c2c17f80a904e60c9419083710c7a0cc40fd4371815209cc192832103e60cc60198cb285ff0a6c054827306aa0d2412882fe861702a4139802f301608fc16980a904e659cc65742d38bf20b4c185829b015209cc1aa83491a3a32cc17f967304a10c2e1698331061602a413994ef1a125074646433185363244a0e8d0a86170b4c18586910d060cc465a84950936325463f85e700865c14467973c866317e41a486c70d461c841a986d50d221dcc14d80a904e653bc1aa82d5064659cc128941d1a3e348463b82af121629d43ae87150f0e346c68b859114dd0c2e30b8c9a85a70a6c054827329de0c2c1698d3b04ea34a2185c29b0152349469b82791a450b4e054827329de0c2c0a182d286170a6c054835506a60d241ab856b19210b4e2fc834905a61a8c1a986d50d221dcc14d80a904e653bc1aa82d52916070c1258323064211041f786550616126c31b430b86421ba40e681d114c90b4e14d80a91a8a32cc13d8e55029e35e214dc2d30a8e0a6a17fc6d90d8e0c842ec81f485a70a6c35686a70d8e1b6442285db015209cc1aa83492ce6093c357872106a61b5434d8773291631e43738d7f1b12089430c85c5159212c4565878715750a6e05486d50d8e0d541a9834906ae0a6c6b586a10d261a94637948b1ade1dcc3908d711a52359c68982791936392caf98143029231b41278cfd19b6042c11280e7138a272c4e4866f0f1226f418289c0853735ac0e18639193502a616980a906e20a6c023861506160cc46b58e4b0d420a5ca458d670e2e11cc24793dd05fd0cc624d829a861702a418588450662151e3538cb286631c5c17f82d306aa1b642fb830b01520a6c023861506e235ac35082931ace11cc24793dc86170ecc054829b008e18541b882d30db20d541a487170bee0bfc39686ad0d4e1ac46bf824f1a3a08942f3833114ba2b4418585468e5b02a414d80470c2a0dc43418d6b0d421a946b38d71059612946b2471789420a6a358c6d50d8e1a9c357875485ff02a46a786a71aa90a6e054829b0d621a9c17f967319650bfe35882d301521ab4a45849506921b1c357872106a61b543b986a706e20bfc1858cc91b12))))) (q (q (q (ReplayFast.packedGroup 6 0x237cb5a93288ce7051499446398502553a31bd5d30cc118260b697092c41181628e96208a8f09cc77d85471caa09ec55f91a68bfb58840b692c88b2314fcb0045479df6053c90845198746146229bc80702391386b2a94290ba61014ae244119d9a104427091110c12444c13d85912241104688b86050a8e3eec29b91150bfa104488f84e12d5a444230bc68704525a7230acb532da6309a2fed117082217f2306c2b50eba19da304c14f2235181624c91228bfb1254a2045e38bce0abc59045e18556176e146826a8b2b0abc3394591a83a4432208c411221a3b34a0e9120882310448918499222d14fe3f38082882344842709111082208746f5853f09e63b322b5c69d2a9914fe29f8fbb0a8f126c88b453f89c24444887839f10661fbc29b9523222914de24a91168a0b52341cf44118822445a279c28d2ce5104689084f31bd600a433384e1222233b4675848709361a7c7dd8495222a3b340159673092e5b8c146911d0302444c88782d7073e06c4417881d109621f40e997290b820cac88c865d20f25ffca25942b300e210cb528411205113ce88b84f3092a445227bc0392c0213d63f3940089e73b3401f911700421384888846709e61a2489297ff092e446488e88c110ea1f94032911b01d6052c83c44f3a22e00fc27091110d6e126c7dd44e7809e11fc99944e189c2445a272c6a1303d138689084e109ca139c88644e5892a445424d8fbb0932448cb6b911f09ca518cb9344e79d9a446c353832d0532198437b95c30026229c83c81c3092e447424c9123029e553c88995d3068a44940d1832b221e1d7413c8afc89cb227ca0296fd221d13866f595f31d99049e01a8126896b1034aee84a305b112c61c2872088831b9425b888285a7157cb6882d309cd10be29d96e887df1bcc1c5853f0e450f9e400887909ca12d426c4325805a01c2190c50f019203ca169c87b11b10b1637a96c484b3048c1d540d781ba035a127c0cd0175086655885e30dde1f1a0e5c6f30a721c8a0d1d44b0cc1044e01582452f9d04462fc86670ef61a143ae944b184e313c304860d18a651bc56b40a78afe086204cc06b014e044c04c8c7918b20b4c14c88452d3e050c0968c6518d60c9463040998396029c089809900d61b1c1aa835306921b6c1ab83210222229c0a1941f09ae068c3738d77058a395426380eb065627820d1c113014e04440a181cb108a229c04c8c6f053204b40d18cdf1a2e3524696832519e5068e36380990db6029c0e58111114e135c1a48357022601aca0f80a9092e068c12784b30a2e18fc19641a3814e072c0898145053202a436381430daa16b43ab86608223072c04c806b0d8e0d2436d83571946125c27a8cab0346320c08884d7098e03ac4f884df092a32520d1c1130282329a089c09900d6029c1aa835306920d5c089825905a6068c6598c891946320c63780ef191a0fbc6538135115e0f9c1ca814d19250fbe24b81ca87cf0d241a9835706aa22bc6448323030632ac0b289b883470964169835700d602641a481130396029c1a988a7108a337c6688ce719a6068c637829919aa0f9c6708139029e125c6678cd90306338c0b28279136d0f9e05382590396229c169809919be068c36386db09ae0d5c0358349022623b2169c1cb00d6029c62f88a718b109661ab806b01320d2408981cb014e1b1c1aa83530db60c8c05184d705a631e46388c6318b231bc14c84c701d25a7c4eb89e304b250244ee42d386ae01ac04c83490226029c0e586c70db6028c26b82d301d64d0a169c0a31aee328c6808c6f108a0a646968d17092e35d41698ce10272053c67983251a910b4e07383230642275c4f189e10a220eec67981371a91072e0358c6d0132356c2388d6b014e1b1c1a486db06ae0c8464d8299283e5074ae18d130062336c26b80eb3072131c24989d713c207440e589f50c86270a04cc09905a6326a17fc4672c990b4e04c8d6b014e0c8416996811a2631bc69482992b8600c466d82ff19e20c94725814f1abd0c96191832104f20cacae642ff813204e46af42d3813235ac64d941d013235ac64d80a705320bfa04cc3ef014e02a404c85a92fbe5adc12786d906aa17cc36a83530db60d5c6578cb3192a31bc24d8497093250246468c7f09f632ac3bc8cb50572179c5ad8b590abe2db2127c0a700d602a436c86c706aa0d4c1a483570642229c42281430bbe093c1968d7f0dce0b14b188e548133029c05486d90d8e0d541a9834906ae10bc04c8c891a06211414c82d281330c9c191849706ae0d4c24d81870252125421783ef014e02646578cc71aa633d445384672b6e339204cc49b092e10bc1f78023014e1b643638473013221142ef83e71af61b9c66482252cbd02666578cb31956126c192832118fe3214b2f9479042a08940738c8b19060a4c04c442f8936120c1f780a706aa0d4c1a48357092e12540c3842f1aaa33246818d7b08ce12c2217c32706460d5c1a98497030e04a424c8495090602a41aa834918de50242178c7f05320c54bff944d0cc110be36a83530ef20d5436c85f706ae061c054842f08ce13842208d2f19ee4bdc48344e19afa341c258c16b120d110615c8b5716a619a45a8442f8daa0d4c3bc83550db217dc0548d5119f6349c6ab816b14350fbe03580a701520d4c1ab8c6d18f231bc1f784970936) (ReplayFast.packedGroup 6 0x116427d4171805e00cc04c835518b105660ac802f0ba62b3c0c2817085b308a44924185893e126424741718e5e00d40198011089d05663978035006600440ac81710e961d240c295cb2a4e0fe20c2c49902b207c401781eb0b9e174c32d86f70caa061424f960a82e30564397870d03e200bc0f585cf0ba6196c37b86550eea0d4cb3184310309056625185730e5e1c340f8802f03d6003c2e785d30cb6195442e84530c42056416c83530806598c2038575130a260c4c6850902e1114e3d3945906960b620acc76b0f4e1ea43a4874b092e1cbc0f88035005e07ac00885cf0ba6196c37b8159286e12742ba84c109aa13f4b058171923a24d44ae898d108225b20acc035006600442e9865b0dee5c540ac815b02e261720c2c72f006a00cc0088185089f512cae595270e961d241fcc12902b106160e1849f07f21dec3a587490ed21e9c33e867f0c42070c3ac895d12ce263449a83bb03090fe639783f9107e2b9c1ac834b0be65164310895d12ce26344b6893513160eecb484431801e101c0d1849f0932582a203c46106b21dbc24b85f12c1613c422f43f9abba128c3b943f788262b5c62a878f0e3e150455e435580b60b7c1a4835529de50741288caf04520fdca9996b9194d0fde52f86870d1632d465c9713194d0fd65548a5905d62a421f3caab153e145455143e1848a19421eec01904e10cd6209868305da2492141c1bb05060cd21c4c34b069a0d241a8834f2bd10db611d802f00ee2fe41be81f2868f012cbae4321a5e641740238e78863b18bcb3b430d8246101cc2f41e383c659b2183c1a529310b4e1c0830708710a9e37984b084b3148c38c424b82fe5cea110cc0f1546181c6064203979630941dc8bbc83cb0a54b3941dd8d46197a097c03f01d60192079c41904ee5e3a06cc69d0441032634e873f0cb9031e3a486a52c310316242810522c216a448580772fce12cc05480c9035a136c18684951246539c03895f9005e031c34f869707ba031479488871e25031e08285a9090a242c03b80c909b612cc054892329ce01c401795f9035a0c34bf391610496081c07983dd018e03640a38c1881e7041424280770b52032426d84b3035a0c3448580a9092a248ca738071005e092c1af86a3092e235c21d84fb07ca0fa436286d72a2d0366082848500ee16a406484db096606b4186890b0152248ca738071005e57e422182a7249e24da062c5a9090a12cc0828077019206b4186890b09b602a449194e72bf201c401782a722c252dc0638431018a235c35984ef29bd031e24281050b52147c25980c9035a01dc26d830d121602a4a7393e301b201c401795f92fce05643d6843b155e30b43db87bb0e6a156c221854f0976134461740c5820a01dc0d6830d01525f9c485818b09fa016c21883d507c20fa446b86b30eee1cd42fc863d0c8e537c2df8b23018a13b436e86df025e24e40ee80f315ea2b745788af9139e080c1bb80c683bb0fe41fa8aee81e7238c18d836d01e620044018847118e080c38c8aec825f28245068a11142e284c4db8a0b07ee079418e820306da0d1a06cc131025e617421d86d30d821eec26c85508193121408280770b5207741c484b30a9e191c46b97d701b2125434c94b70d461eec3d8854b0de602a4bf3890b22c20b4c72a80c904b216fc490844303ce09c40f4854315f503661af845301b10b4e2d484850966041403b81dd129e235a064c5a9090a12cc082807703ba125446b8699296e5f5c351854f0f761ec42a586f30c8e51c41c480a9121645840c584fd00b6395412c892102f21cd436e84cb099a17641a082d312c614b41da836917822f0c5df89e50642113c06483e68a5b2f845e78b4917ea17fc5f342d38a5a0b4c1dc8b8517022e1c5c68b290bff17fc98642d396ee2dd45b98b7913be2dfc5bd844f01920b4a296c3bd07862eec5d98bb5166a2ec4337855f277d0966bf3807701c6539ca1a95f907ba0aa412c8b0483bb036c0ee86c52c91114e017824a83bb255c2d484850966235435180db185a1a64beb89270a5a1ec424b958b1caa041438984dd0d0601dc10a97e70a3e458424d849509f652dc36983af04e2150c4dc82a503ba00dc9da936908ca114c43987d50c52179c9dc49b9ace63d7c79e8ea91f2e3e4479482ad0bce2ba22a1c2732ce6150a4d2c0912dcd255e2d488d5090a12cc4a7c6a30286051c7c1445388ca114a493c4850b52036c082892691ab036c2d484850966041403b88d5124f496c2a849238b5212cc1ac835306ba0d6ca4b88d72c921b1425d88d50aa1235e2a588d70a9d24861fe84072cad242e388979891b3087c52f48b7853a1992457c29d302d227e2d286ab0f9505ce0b990d89137137c2bf875d0719224624388838d3e12ca43dc7152d1121e614596b890875424b9348298ba64fe2413cc3f18821e4c5ef48258d2619823ccc74b0d3a19923a9c34f0696061a1c4c3870712153a39ec44d0bce59dc626472da8160752391c1bf059a09aa38bd0cd29b51bd637d83408dd3087401084f68dcf160cc0c46e58b8a21f20f2c2030cde079236cc401030d1b3e20c827b05e91a6e34d923e8d631ab4bef469b827244a472588a721361a6c70d95f31ca91a6eaad8fef01221814be38c348ce7392c72a84971e8e229caf9849b186a3934868902f0ce6476408680e702d6)) (q (ReplayFast.packedGroup 6 0x14a426f8218830b174c0c28f7705ce07ac7ae80df026a3b7c0a08ef9033e08c47c4419f892e067a193c29323810ba624b8f8883d712540cf40c18182156a0cfc5d31ed506162e98f6b0ba606147ca98631f0106162e9819f1df232c465781eb09363a9c7c081850b363e2409a816b0302243216cc5cf0bae174cb0b8660843312547ae41eb8ba6067c77c8cb1195e160c7c481851f01067e2e981411f01061626997752d96569a0b8c23700ed028619380a12cc505661a683412cd101b632a865b0ba60b64036817104321cfc3a58159006a00bc0198011030a07ac249819f0b56056a0f5c495030a195432d85d300da05c410c873f02b200bc0088491091e169c0cfc7c92fb214ec1fb418585d208643a5806d05b2056401a802f03d600cc00e85d30cb619543dc9661030a056c0cf94f506d611dc24e84590aca3da21b5cda31eb23e14bda8f3684330b6401985d304323e02197c0432e0908661f3849704320f9c03682d902b200bc01985d30caa061424a96771efe3e14b888f5884330b640198f8680db19540f582e904320b6401a802f0066174c036874b0f66056c2d685ab147e0c8a110c4951b3901b616c80331ece19540f582e90442086416c8035006600442e785d3093212542f78621309a14e4298806d0b5213040ad87452cc50ba616c803305cf174c7c0421985b200cc2e982191f010886387870b0c41086616c8033043212647b3421984320b640ac81f1006a00bc0f58033003a174c0e1865b0caa0884b5b8f6684431bdc2e096770c420d547608f6709365fec6d1847304420b9c264844b0706218426c84bb27b221ac197936520820ba4464432fae4e579c83493b30ac22322174c5610ac63022173c2e9172e2c5c5548c2717960dac173878f065d0ba61fa8607162a2e546108bc905d20dac1f843f594b229fc54883f5155a0da41f8c7a1065f0f041f8841f065d0e0e5fd8a9f0c0e2ff21aac7b50961086616c8159006a00bc2e986f70caa13541aa870b0e4a6134b6a8219069e0d2439f9663070628fc73393773072438a1c1c011092e125427c84c086ab00d416c802f03d6174c32a862107060d521f3c2d900663d9a1aac4d5147e4ddc1f3835506af131c871435597fa18745ff42d9805e07ac2e9865505b20d541ab862107060fe451f85d30caa0b642ab81eb06aa0d5c3108383005e0fe4b05855908ba15221fcc65505b207ac1aa835706472474191898a8707125424c967686eb515c27443578aae0b642e9865500660d5a1aac55705b21d0c3a4802f03d600cc2e785d30caa1c2ca2c984d06920d341c5966328ae152c27585f306aa0d5e2598f6a86ab12ccb058989123a181c4c543238c3a263216cc02f0ba60e0c32a865b0ba600cc017803506461d0c3a4875103d60044b3082d9030a0d542a9859f0a5e1304b31835106ba0d8421e831905b50d562e9802f030a173c16c95e10556598400886550cb600cc01a832307f211843a187490ea205640f58013003a0d54b31945709d2130426e84eb06ea0d5c6d38ec51d4e3d747c480392bce21d43f287f1265e021c77c816d02623b7a1bacec91b563e347b08eab007257ac43a87e50fe24cbc0438efd02da04c4771435786ae3d8c7ad86850eba5c3c56b860b18a50d5e2f3845110ea1f943f883570d0a313c39e878718710d5e6d68ecb1f1e3ab4b06932f02da3bfc0988ee486ab0d441ae836105ba0b6cae98319026210f2185ccad192e179cb878cba85b3155c2e9802f030a0b643a486550cb607ac1898e470066004401a832307f20564a148e9b1e323cfc15c837485b3004432a86f70cb6174c019802f006a0c8c1fc87490ea205640f582df06160e0c1aa8557026210fc1ab82d88707126c250848e86ab0d542e9802f06160614b3082df0022195437b865b006600d419183f908c21d0c3a4875102b207ac00e85cf05b60d841a6966328ae10ec4df84e90a5e04c41ab8eff1b5a3e3c7568f950452597a1aac5d3005e0c2c0c2966105be004432a86f70cb600cc01a832307f21d0c3a4875102b207ac1ae9663137e0fec297848f0262126c21f835705b21014b8a82d685b336b416c8f9486170b7c00886550cb6174c019802f006a0c8c1fc84610e861d243a8815903d6004c00e800f0b9e574c1c1942b06ba0d641a583552cc610fcbcd84012cc206142cf945709d217c418584c087f31d0c3a485d30caa1c2c217984d07ef598c29984c087071d443a194cb0cb6004cae982df0caa174c019802f006a0c8c230874902b207ac00e800f0022173c1aa843f08760d441a683832cc659840c2859f28ae13a42f882d50a9a067c185c4eb01160fdc203843107f209dc7938f1d06163caa218cda50f7e365a203cd8d1d4e3a6474e88dd1d550fe649d891305c624b21fbcf1b1e9a3d446cd88dd1e850d563a8865b0026574c32a86f70ba600cc01781f10e9205640f583551cb20d5c2558e4a86af5cc41ab83f705ce2fac5ec878717dd0fde5928b0d0f3e2c621abd73107ee509a1aac557030a0d5413b8f2b1e5a3c9c6cb8687083208a454b435586aa36b41ab91910452294c1da8a5686af2c0c52a82ed15fd0d56b98841916190c8e3a4875106460d241a994ef28b20d5c04c82df06aa54cc21d8c6b18fa319c63084192c890d5e1a486db06ae345409896610ab2155c085854d0aee) (q (ReplayFast.packedGroup 6 0x1fbc1569734824b06eca149655024a0e9c4b1c01b009a0b6a4abc1250035253e27d8056879b105c13b83cc9277179c2ca4939ad7218da49bd41102c24b22493c5e70ddd248e97e941d24612486146828524dd23760128043036922f601f88bc8cff570c00982990cfe590a46bc02529fd1aae35594f491ab41940238e7e918f06ec31b451d8086147245fd0ff2be6377a45ec01f036922d614693ef21a922a614693ef0c6d221e9ec81af0bc24f82440c27b1ca9217e161980d15b61a0242ec021108f05841129502908356049fb4803887e1dbc4b64801900e04623dfc01700962b540f947bb875205423dbcee3026a3b223d9c28b302d1ec60738fac8f5b1a343a4859d159a54c434a85cb0eca515ca0947a9898617323d3c2b92e7d1dd620b97808ee70abc292476f8e26391c20d81fc8edb403c811839f20e10b4e54782d28ed700940da4769855e0e7c3b3c83529d91d663a695ce8ae716243a4858d0d3a1c6c56687c1099615cca9843dd87ba04a23aac37906791d3e864965d216d1736012827b0b991d160218f408483002c120473583de1f6a397c02125851c7e146865e8e33008c0148e208e27105c7a547118e961a74330470f82c204cc8c4470d85021982377c0430ddd0e8e1d1826e8dd70e5437546f3891242ea377c2b913f5165613b85948dd704d420846dfa8523ba2362c04903760a1ca149743024d1ace13c941a8d3309147a24697acda2c7a309c6131a2119feae986c10da222fa2b4c2b90ad1147628e953a8cfb0ab4090c39502da55643f48807105a0484005825a8687102ca3382da84c30d0c130467b89b60e5467446518d3a54c2323c7f7000518c6ab2811885a30b44314d3ef0bb5188613c95c68c3b09e468845ffa7ce537426d45ed83de2182227c1f7154e113c3264505855e087413a850488a311442f682a2840f081c318943c8be74bb44538f728be317c45028a1905c628ca2f8c5f114060b9450345f185c20bb450e45d98dfa53022e6c32b0b9356741204409a5da131c86140b38f061e244d840af8aba05aca8640038166000c057437b8812128c41f41e986f607a4b8e45bf86d65bfa108c20b0422006a2dec6212832308a2dac26b2862554a2b9c76728bd15869da92fd0d0e4ee22a1d84f30a243d22a0c34f296914e690480e721e914d632589f686930d2404c82df08710d761a8835d0875023e4548f6f011e3d5225bc66f096e16d2064c5d3019114ce0bf96148a635c6c34e91d28a5f1c44bc4452da2960e54940452386a20d7421c451f8e620ff41eb83ac8a2b145415a82af2011145680d82b92501142616b84052ca913c610296fe89df081486682da89d322042e444e1804658fa26dc2770dd509661bb825889930a14270445d852e5afa22cc46d11b910be3c6842e87ef03a41fb44538f0214d2228c5cd2a89113e10585bc874b19cc96243558dde0d520bdc30307490296012817a80bb20740524001800201720dac279036910c6c0794d8885f1a0c62b420f8e1e083a20fc01f2dd5103e13e9446880f11c4c1c43f98042528a1fbc0272f050fd613d9606858f33fc16343f182da10421f3c265155d0f4e1bc83fd07a610f21edc6fb0e620f6c3aa43a5881a19ec82c438387fe0b521b5c34d15710c9e2f389fa85b3433c7c741efa7b221acc0141ed83da19720f5d475299d077e3808344833f517c3a18660830f041424495f8830b08a427b40db869e51aa00ac5d31f02174c2e78015053a1d3c06d8f930cc21a447b540db802a173c2e9874f196232bc0cf8f89030a036c76281871dbe077c7bb94570ab6504c0a3857d1f2a073c77c41df8122051c77c87332aca55d20c3c13b0029036e7c081870e8a0a7476296b9028e1cd40ef8f8901b604ec76f41df8eb61db47c98f6b0a323c9c3a281471df20a74b5c8683064e04ec79d8edf055e19d424e88b51eba1fc4a08836a830f0a7476283a51dbe3e04b5c814701b63e2424b8f6a81b73be4399880711123dac34886a309363e4c7ca86e71d4d00562e98f81002a04c42e985d7002a3d340c28ec50b823b7c06d81870da61d0c0ef8ec503d6009c2258f6b0b46156c24a84d71eba03142338da683d7130c263855b0b3e3dda0c3c5d31dbe06147628091030e3c9c7b584971f1212547ae849b09323a9c9a08f9283bf21849ea93e6830f173c2eb85d30376585cb8f40db871e0e54b2a8f26802b174c7b585d303be3a9c00a865b0caa3d340c28ec51df232c46578f810e921d0c7ca96630836125c24c8f8903463e4c0b585830eba061c07a859b1dbe292c5ef89bf01b61b620efc5d309363daa00ac5d31ed6174c7c085d31e9a06147628ef9004e170400a857d0b3616842c58f771f2a3e24263841b030e3a9c0ef844b10ce523cbc041df8942037a0c3c5d3030a3b147bb80e902d6065440987df2aea001cac14015892e06142e98cb10b9e32bc0a8855b09863d347628ef9004e17047c481eb28ae12541938f5d1e76105c1c185831f2a1a8cb7982d904e6079c0ef81ef1e4e126c753816b2a461fa43f6882d10c6523c225819108c2119c0708da7117a01d41c78347002a217c39a840f030d0e0e7a68f3b092a3d74173836b89363a9a173c04302d60204abe94a483d7130c2e981851d8a3ddc074858103d6125406f41eb8ba63ddc0c28ec5004e1704225886710de) (ReplayFast.packedGroup 6 0x5148e287330d17052c85f45fb8bf61a2c25187cf026204e43b248418dfa615426b47659eca49f4778468b8bf61d9434584a3108e052c4208e6926f245bc8fc90e508d656da420c14f1c96128c03e818107e22104a07828d0fda5c4c47f948f152d211e2fd8765028a1a2a420c84114d22a0a420c043108254ec3f5884b108e09d433e4847a5322304717468b9b3e3d9476b846b0d151d962fd8765028a053c725888707e2503c3f6888d09e629a442387451505221e2fd8765029e392c251814522de47e453b816109e61fa494e88072edd211e8d8913f2eaa4a623b2cf651dae118c345c6950d1517ee2fd84a30eca04e409a80431e123da47b58ebd0b8a04c477895770fd2206c1fa813b1c951d962fd84a30eca1f3e09c8f688ecb17ec021813902623bc40b595770fda523c52d45fb89461d942fd8a67049a01f43e7818111fa0fc4423938c8f9f17ec3b28043028229d47349259271a45bc7b490e5004255bc048805d0fba1f6c3e78887253929d654485fb89461d940218a950bf645bc7b491f914ee053c3f48e4b100e60b4279929c8bf701f40218765152a06041f8940f0fda523c2fd82732e262a5c72596b9029e605c7848ef11ed63dc410f841d11fa29d44824a9784f64674ba292608bf7010c3b28a9507e201f40c08a97029e3c247b5802911fe17ec1458f1e952f010c3b28a9507e2503c3f4881b100e392c54b84f307e22a0c0a58a9895072a0c8964a9980522a6489f85fb22e12a66a0787e91036201c28e811d001602441ca93eb21692a5e7848ed71de23dac9f5800b2b192a560a28f091ed23b5c7b5953b0b8a1fa440d81471c960504548c3f51d791d962518764951b05147b44a8b85425ae2544c14114fd2a0e33e92249083010c6f9912d108244fa53fc1451b3e3b5c2fe8ebc8ecb1d94541807d23f235948b78f690f5a05840a78a7e950701f4346876507e2503c3f6948f06a65ae41508a5a86a729fc3a487ad0b3a52241a4c353069129fe0c08a7114fb10fc4824a5b99363bc43d688d7ae8a3dc21f8c16b07e11d960a281411ed23b5c1678ebc8d2b010c53f4681887e246a2ecc0d709f10e6e17385bb25c23d9ca8c803124ae129c825839b1cce17649f6929a8bb3010c420439b894e412c2dd951924ae0524725827b0d1a04f48fb802907364a6c14681330e3e18dc8b685c1035e005ca0884a30fd21fac9c1881b10965ca40eb943326ed0e6e09e91f7094e412c02181491c960e6c3f48807305a04cc8b6405d843a0e6cac0805d0fd50b9e52d92e121c63d9c2dd951924ae0b9c733821d004a010c34693f708ce1f743ed95811036218c9ec886b2536235c9f096df2bee0a342e085cb0ba20aac26e85e50896176c136868109860064260943685cf0b9c8b68091094614749c142e78b76546492b8d631abe010c346812d094604dc8fb93831c9655dc0b5841704f60cac3f487ed05ce2144a47857d0b0616041e8819127164ddc39b80e109121c6c32e86952c0a15442e587650bb1017602e805e94b7129c82548d7804a1c7c32f929b04e60a840d897731c9516ee46b90e30b764b8452d8f6702920a6409e8e4b23ee04cc251916d14ee4e0c0b087e9100e0474bbc8a7c91af235c733801f270a11b452d8f67283a495c112950309464e0c0b6965f22da04b48fb4a7fafa254ea53ec38f301a4a6a46bc5bb25c257cc7b348479cd245bc92c91f9004211b442342c1804a010c04881b511ae392c3f495b1058129ee3b5928094ef010cabb941122dd1a3e02193d92aee1a2e2518f688c23202c3f694108b773d9c9c28611283a296c92b80290b8a1a2c725827b0bf64a6c146871f0cc25c6c37b85df0b6a16ec155971f27c204cc3f490e310360fd2345d257043e296c02182a12c26197c330938b0dee1a2c2ef868f0b764a6c537c3df04dd18469c2941d0c220b7c537461194b61194308498393060e6a347c2ad04ea478a308c68f0d06010c4278e4b2ce609cc14f828d0c22087c8f182ad253518469309225083209dc53b45fb843e010c1cd82ad0fd21fac40d884b10fa478c30885fa94f350a478f4a7780860e6c15690a70fde1fac41e884b05ea181e30395f694eb0e046234a73aebe3a92538ca711c9529be533824d089a123c6224a6794ce29bc7354a718ede5e548e24a6f94ce38ec10f8e1e94db5b347b94a5d94ba36d2534c27704f64892533d31b25ca08949164a65a53609dc9704a5d84f636ea52dc4a70932412a52cd01b201209dc7254a558136030a108c2110bed286e0b081351dc1285ea798f288e831d04ac54a139b1e230476148b78ea222da508c94505c225b2305c60b0f49281e757816d1d85280e347953093f756642e095731e5127de143865e93e35bf479549e58f66198c202874d05b641641a694e8873b4f8432687eb0bca212cb2641b9850e50a4b2a81b90739278e15582b928523c8a4efc0112c592776145965a93b709ec0e943f38d260b0c140826b2e260fcc4e4c2c3301a128cc0e49c38bfa3b124dfc091016126f604888d693031e144c846c9aa16574a0b7c28102dd10b626a96cd13010b0614b95ee82df341436482c1002e0c54045842d0cc205bcaab480186563952167c0910a3905de167817707d90d061c7880082b306ec142802b047e07dca4885d5068205641a582db04d526e649d8e549307)))) (q (q (ReplayFast.packedGroup 6 0x561cbcf496b8832392a214c429086a0414afd4967805e01cc1b694e68d2704142a7405d80ba507434940bb805e0d7c1a6822f2cd202eca75478388321e0a25fc4bf01ad1df64c8877d24da2f32413c827131d1df660a8c130efa304206bc0d709f51e760c481ac884322e44fe81f486d30da4210479787e2609c7ed4793949629243be8a4681ef03dc05d966927ad1e463c987910f2e1e744d8479192f61e444be495d8046009c6c7479fa99a5fc4b91879f136525660a18f66927b39c49ca48ff91fe24c44d78781135924c63cd878b136523fe47f899c90b350747b3478d805e10e4a4c972086fb24f449783bd126102de05b80112bc508ee017823b06fa01ba3c4c8590f121e743c689b28f1326ac3c489ae8f2726b44d5879312f124d62a098568f2b24d452d4783976e2e241de8bec8eff1dfc3ca8ba2816726d4059972d12f518463c186108c37186c4c34827931a1df44c84783904e49b461e878317b518463088e58926b24d41dd9626926b25641e0896490b325e44bd878512fd20962178e4a8d1b2df45d483b5178d10be91d896b07720f0c4ac41fb83760a1c0fd41c797e2071c628842f0f222fca308c6110d1a2e841e08bdc8d1b0f1c1e28b828c232bdc58d83c31611078649a895d078e0eec4c7885912cd01763498a89029e2a2434986110d1a017409c88a880bb078424f84a7207a392c2519353248e4a444128a8325a60ab402e812122c518460f0849f0d262a2425193530c22396c923802126aa0894253903d08e6597c0a291e4904b392c0f0849f248e4a4413c903d0d262a242519353028a0a64412813907e250ac8b1818119b9017624f81e10d264a443088e5b207a491c01c802100ba04cc86d4a8983c2127c9a84a8394d209e494045918072164233ec2770cf929fe146964294f720843fb80009407280c5494a7783fa0cac7d24a758832260a52dc92f12620ed44994a0395821e0c56146e584f200a40d886e5072a5b924e4c007010d23fe4cc879113351846253861091af3dac7b287151ee1184624f86108ecb013c99a461183c218443b284a311ae13cc94848d7a07a4d4caf992d3029e392c923827b055a048409c9162917b1d4cb63488790364faa42fc34d08710bee17d8f06908f2e7c7a1476583c24d42349c49f0c211a3e155838f04d9184e13d82791e3118460f08f548c1321d43f880868b7706c413c832b004a184a26cd22d217e29ec8a543f3ab4602c21d1c28b07450b9e01f929b0ed6495a163c4bb09b10b0e09688a88583130c103c5c108950786161941d05ce0b0c25395f30d2611340f085bb07e60514b97814b094604e472582071fe636fc8048fab117a3f12103c44d0086184430487e90fd6201ca3a972b0d1e582cab441e185ce129c34981e11fe6081cb97904a840f129c8258e4b05ce0b0caf984a71b7e00fc014844d029604e47d588471f8a06d480441e185860b9c34981e12e5e05240a182c683c3081c16082c303c204cc163c4a3058e119c01191f727064cfc87142c785ce0b0caf98e6683c3392c17384a3089a078430887e9100e47dc9c1929b2ef245b2160c2071c960b0c1738693094657cc226813d025a078416093832536438c163916c8583387c6f98e2f0582376a103ce4b00860b0c1738299104a1a4ca9084a32be611340a2814b2e2604e410386110fd21fac40394750c125cacbdb868fa1ca41fcbbc90b08c13104470491b123f24224163c39501221822161c76505ce0b0c64f82930d26217c2dd972f2e26392c7b884a31ed20b1c778841b0d1e05ac2c18811032d0b1e1638141026229fa42fc2c32dae0b9a161c2e70d260b0c3d6d72f1ecd1846a0783f114ee47e2161cf670586392c173844d0946129c7848f691d3e010c30883f31ed63c7c13c81311de255dc3f4881b026a3af42e28d108c230b0c2538e9f0086128c7b48e4b02623bc4abb816b0fd61fb4425948f0c220d4c7b8461185ce0b7c04c87ad110d0d4e2c1973885873b5c1a98f6683c31a4c161828110be603433081e130350d4e2518e4b06a60b9c2268847094e3da474f8f1f1de21844bbc48478d2656541408639040e20921a9c1411dae0b9c2538693089a211ca9088252e26081c1a98e9e840f60344e482c303c307841038310908f0b9c2538e9f05020d4e72580431e123af43b58f1e85cf0d4ca0e82e68737175c36e42e789460e6c173814d1ed20b9c4238353026a3b5c77881651c9623f408e880b0fda50443b242e7908e3bc47b48f3306a611341738ebd094e3a7c021957702d61fa43f587ed10c6212ca4788ff0b82174c01397292c06112c7b284c32826235a47fca0311ad211e423839a91fb0e3c1ca96551e3d211e7b48141108d221eb948f64908f0b9c75e84a71d3e0b3c3e7c1311dad0d4e1a9839a8bf7118c11843538bf60d4c25381391d3d0d4e2fd8353094e406a1a9c5fb06a6129c7f943538f9e17ec1a98765094e36fc7e29009007e00840a7814b1c9606d47d547cf8bf60d4c3b284a3051a5c4c0a584a7209a1f3c6df8fdb1f8a41547d580e7083a52ba3e7c5fb028a1d921a9c5fb0eca0514251814f1c9613cc2538fdb1fe63f14826900906a65e442c0904886a7392c5348fdb1f8a40240b2835303625de4827961127d51d962538e9e8bf717ec79981390bf63ccc25192e30086452ca9d87e9100e) (q (ReplayFast.packedGroup 6 0x51479945eb82865cbc7994079836a01542f5895925c21a149c28e4b02de011cb6b8f6726a2399c92b812d027a008c01f807921c517ae250805488a33c841cf8f0a83973c741cf8f06836b01740da84511c9610640e5925f04f63dbc096813d058645d487592a106560e549f385bfa9720f22228c05d02863dba21dca8f087506d602a805d25d205bc02392a11cde008c0da8e4b0396497c2288f6e8aa703dc8ba445180ba04b409e917501ee43aa0e5c05d283a3dba0dac1430f5903de1958279036a0e549f3880d14f6202202ac05508a2154c7b4814525c61dec6b280f724b230d413d841900ba4e4434485eb253a0a340e585bf161917ae0d880f28aa711440a18f6888a3015422885530bd60514344875d0ef618b415585150286072a316c77b00ba050c72584190c065b4c2df8bee8c072dbcbbe8b468bd7114402a85af828a4b822a9c451028a117e02e938888a33a7c22784511ece117c344875d056a0cd478f88791c96106413d96a308fb05b43e74335866a0e7a22fc77b1e12326c07b445180aa3cca227c05d1edd111615a80392d050f2ec24883686470ae43b386b283970a3438f866104da1cc4a2441ab98765df45ec40558ef60b7c04c80f700aa05140a195f3027a04b4ae182c3003a392c92b81ab209a43948b7929d1cd2071e01c876a835701749c4904b1cce00e403c90b120fe040e0d882792ec501e68b681b5253501567b3814100aa3da402e8f6f0eba1dec16f809901ee3c247b3972f1c963af419583cb112e0c8c7b28079090212a203cc4c70afe1dec03c86970206113c5d18b9b039606ac0e343cb9c963c2475e832b1ed201747b7875d0ef63dac19f85c50d0a3124aaa8baa80ab3d9c0a0805483d304d476b40558ef60b7c04c80f71ece0174b9781e91d3e367c01c8f691ede1d747848e4b1d7a0cac02a84450502197c0d186610ba212a41a28b990796113e2bf84c71746154c5cd44459d7a392c78f876b0f9d015602e972f1c963c2475e832b007200a47b48f6f0eba1dec230847108ce3d947aa844500aa2eac1a293e52cda1744329444580ba068c09882811dae06d478f40558b3e11847258f091d7a0cac02e8f6f0eba327c16f809907ae2e8c3bf879b0f422ebc5d68b8d0e861c742128055089e11145d2444f8c5a517c275845e87af0cf49f283792e6107a66cf8f6900ba3dbc3ae8f091c961dec7b5833f0b8a1a141128c4915ae07a40a08bab06bb0cac75e435586562eaa19fc77128965d2219ac8350ce90c8ebbe96d328e50b1ea9396d304d908f60b698192d52021a104d6212d5260620f3d41b1e4503dea0e8f7103ce08f407b820900ba512c19f423d83ce03dc104805d289608f42d78784847b03dc017805d1e5e12a2104c209047a08fc80b93f12ac225ea11ed43b131d082601785d30cb6513ca2c88b9135907862a882c70d2503de07b805d03ce512c0f081bb2caa0a1ca148731080a0b6c1af8361069a08f419187891f0e197c49c806d01420822191c2872a22516211ec3d706d507867b883230ba6079c7b3875101ee0174a258335047a0d740f096d5067f155c3c241e18e9a1d443a1805d0952167c228847d0dba515c27581e0847b0c8c0f38f670ea203dc02e82d728961e2419f82e1047a392c9f884190b3e25e44d88972867f03dc7994335aa220c8e0f38f671ee20174a25832306aa1e142cf8a3f09262602191c78928b261341a7834b0716167c098879c8603174c22741e1834a152a07bc2932a220a4c32f81e71ece1d4407b81310db503de0f3806d1ece07843a1829300ba0c041aa80f7127a3e5465d8335064617ac3014335acc6173c249848f0b3e515c27581a50a990c060f38f670f221d440f08e590526547c0f4879483c3079c7b3875105260174a2581e1037650a432f86db00da0cd43c48433060204d4aa84335a87622e4a4d41e18526197c0f3833506aa10947b3875105260174a25806d01ee392c47f833f0f0a167c2498a3f03c123fe4928f6b11fe0c8a492c7850b3e28fa07bc425046e03dcc14831291ff124c2cf8784866b079c149805d28960cd43c447918ea204c4a1540f7884a10cc07b4335a87660dca2c41e7ad9e079a170c92505c20cd44da42e192f20b844a841e790b2051402e84a90f220174bbe8859135619840f388ff1ee1079e027802f03ce069403741e783ce197247fc8ff0b3e124c51f8826835306a42ad4825850e19823c8cf710f2221644988661050e197445c85d70e4204c441249ada9765e7a4b4c5e716cd25864b489ad077a258207bc23701ed2a26a148a838a1241624d5c4b10bae19724c6c98d135920961a58aaf104926364bc83c312c124c614e96b912b103de07b94ea8f0b1e1449889ab0f0e26ba3c2c99f13361e144cc4981931626044c648c78d0e5d5a36dc287118d16f62fc85bc8d8b5cdc36243758db60dd22f1c2750bc512fe00884be8843505c21042c382860b0a2c9c0fb0b2513c60249506825f11ac0974301860213c252dc5a72fc5227e2e797708e7b199c60246cd8cce1cf2088c55d02210dd636683748bc71a1c2f14703886e227a079c68901e504be00f812e88831c0c220460d8d121832524c2c503f1291e0d38076936b0b8c4a149b18f421e2c4bf499daac24fc411e81f4931f00bc45c94592b0e0e2c037460393162634301898892f7) (ReplayFast.packedGroup 6 0x118c36a80dd1e111b56013832b0cba02c42e087f910ce112a2d5cf3301ae1e0c02e8f6b1ee23dbc7b286870b563d9c0a08ebd098e12847b28f6b08de3da42458f5517fa137c9a58c068b573d947b5846f00ba3dbc3438f691d3e0ad47b3874902623b5c0b681411d7a131c2d58f09104a051c78f82d71c960e5450e83ab166d16ae01385c5089621849ec95d081bb174c32840d781ae1e0c06e8f3287af2a24acb40dd80ba3da47b78f67028204c42508ebd1dae4d1c74f40d78f063dc4082805d0b563d9c3a48acd028204c40a38e4b0f221c6c24480d700ae541420187c10cba12ec26187790b8213ec36a952901ba45ec379807104e6085400e8ed71d7a0f5c78447919ece3ccc725813102820174b018f6f1eaa3dac75e95310bce1a1c2e085951e3e1b6c78483f5043e208a3c4c4032a6d1e1643a87f12c191e0e25f92e68eff14549ff47758e365f2a396c32b0e591d9e077871da38e38f407390c08d2716043ba455187e2020225fd315270e4e3c82897ab1eda1a4c8b98551097e1c24048978c8aa33db40a78f6d24ba00a498a869322e641448fe8e4b110222c440c814b0aa243a439980910656202c38487ed05c6588cabb469382723db233ac1451ed9194e2c097528aa304e43cb8181121d035e01781050e3622ec24480170aa2035c2a7462d8056180c09e90ec88071f2c20187c08c0716ac08284892baa5814bf380d78976035a2f5c039043a220435b45b381d6424a2a9c34d05b512fe15582ad293a4a7a0add64f02b5123e92b832b21c50c1e547830688bf576c5e2443d8fce53921f9c0ef0b0214a21ebc32b01220fcc0ea4107869e041c4a7433581d25e1473242478fd21f7c40d85cc8483006425f420389024c620f6c2410a7903d601080f680f31dec02e805300f203d40da939123f24b8c344841d27062a2c21f8139186a01749c881ed051a1b6c586827b24b107b68b78c35253a0abc1ca8bb72d762d1a07ac07900a603d40da814b23f243945458c35083604e48fc8c352be639a4073805d272245bc0f6819123f2058482680cf09424d4a0f6c8130fbe0fe44229258836b01e47b4419f8502067c32f40f5a70601e6029877b00f206d41238203151610fc09c877b0ede392c2c1805d01ea0a3419a875d03da452c29681652ef614dc4444335a5d245d4bc892a081eb160c3bd805d0346052c19a875d17de1a248a580f5217d0cd62c192e922ea43aca5687328407091c0da807900a61dec02e844f0eba080c725843f0ede0cd479981ed8ef61a245f787772a4e07b219ac77b00ba068c19a420390f25ae414e8f331e3e3c243448202866b2fbc3448f3285cf1d74bbf4247836a01e42c180530ef60174b978e4b08360b9caf9814b066a1d7412380cf0272128486d80f522c5091e14c813900ba224c1234335829639bc875802306aa414c0b388452542497c09c855285cf014c173808f80ba128404742e780f206d4029805d1ede0b9c3bd805d2e5e392c7b7875d0836068c74f816b12fe22f448842e784e60a4c1408e9f1e125c0478f42478f2e0604123977d1461091e3cb8181149506d603c858300a61dec02e85b3048e0b9c19a81b486ff05ac1a94335866a4e22173c079048e392c20d80530ef616cc2c1805d1ece0a640d193890eba0b9c5ef837f209605ac45e8a4a86ff059c422929b04f2495a1aac16b267a55f41a943358d124b82123c0790b063d9c0a4845f0eba04dc87180f522d901e6029877b00ba47fc3ae91f7066a471434482471c9610fc5388bef00f21ddca93944b23620d2c3c1965522690cd602991f700ba47fc3ae877b066a091c7258ef12be60a64704814b034617ac8448fdb00720dfc8d8871f0cc21bdc1eb85d3233a0d141aa43d7853219843a1871f0dee16d4b8a82bf0272532a1bfc05d307a47fa19ad1f700ba47fc3ae877b0d0a47ec1238e4b1de20a640a581a321120cd42be857f0f421e6c8fa837f233a0f5c1958afd171a2eb413c8385236210f41ff83fd04d90dfe14c803321ae08e4b40830106fe1bd219ac77b00ba47fc14c81a30eba123c19a45eb819e12848f2448f8532224a1b5c13908210cd60a588452112392c8ce83d7191d0b9e0d18b1c848f2a2c77841b5887e1dbc5ec405380a62a34029938280ab1e3c17a40538ef601740da875d00a61a24123848f066a392c20c807905ce1b6c02a81b50eba014c3448247091e0dac19ac14310f23c7c15783351e120a74b5c448f8262091a1b5c2470ef606d43ae80530d12392c20c805d00f20b9c36d8bef1c9605140a08f091d7a0cac3aa8baa85cf051478f40558eee549cbbe877128960d2c02a41eda8960d2c0f6878280f30b7c15786032da62fbc1b58078848f06d402986890eba3d9ca0e82c32536495c101c2af066901e616f8255055e0e0c5b740558d8250d43c1405380a618b40298079036a1d7402a877b00ba011cb978e4b0942080c2fc824680a74b840298079036a1d7402a877b00ba05bc02389591c96080cb6b82e7087704b47b342e79c96011c7b3813d1cce4d448b682e721c5080e247960b184e549cbbe944b0405014e03c81b500aa4b84029875d0ef601746b98777135d01e60da80550d0a01e42f5862d048f392c0b78047028a04c46cf8f6b1e3e3b5c01196d71e1203dc0a08ebc82e7167c80b8105048e05cc21d81ac8c5b))) (q (ReplayFast.packedGroup 6 0x552180c28104d90b4e145871085670a2c4ee83a104de00640df82db081604a2117c71b09121a74bf984310cb60d341ac84390f95080e02482d3060e01ba092c69d0e360c02071c1bb2caa00bc1d483470142038cacb40b7853e00bca1481bb024a2a0c2848155016e258a0d4cf8d1e1e0e7c792410588a23dea060d5ed2b5a51b2054c02f01c601ba038c2b9215d014e0b680913032203c08d40458d2e2e4a01bc0370b5e3cca01bc0c1262a017402284a1094a012401b814500a61a0c7b48f551ede01c4be084f109b25eec7a9869d08c2038475e8f651e3e3dc426384df055e53b42bf92cb115901c601b814501824c5402e8f6f008a12847aa8c9f00925e7c017805301521a0c06b8f6b2076580c03885a5028e1d242f3822f0262041472581410b2a520476b8ebd1e3e06b447e8027050e06a49f38663098620242e08865089503060608147006d03061598037028a3a7c0608f1f055a011402986831c96080c7aa852d1ede19d434e8f7106763d94231844f1ed204c476b84db105e20cc416884b0fde22acaf5960d2e9e13740ae875b0b1e15ea227d729119e53b2159c037028a030478f80530d060acc20ac1471c950ace0a28e9f056604c476b867d06ef12747b442b39ed63a7c7aa96031eda249c22740c1818200dc0a2804505633d4c7b640c1806e0514022802f00a614b40604177a01e0abc83840c18376035c35a85a5050e50a43a495670a120b6ca4d834d018205ce0a39550808b05cc0228037028a014c25086831e3e3c2474f81b104ea3db402e8f6f283620bc40e93eb1ed61a7424e817682e71aec0228037028a014c3418173094a4c5402e869d02ef3c7c7848f691ede1da47b84173808a00dc0a28f1f1d3e3c247aa827500863db402e877f1edd011620a84a1082a00dc35d804500a605dc0a280a9262a1ecc145863b0c7a1c8c03b8c9f27ad011620a86bb006e05cc02984a7262a1a7426c84a5028a1a0c7b48c9d19323c247b78f551c963af47b28f7100521064263857f08c6137c3ae85671112223c4458863116621dc4258857089653b43d187a52a9614a42e185c705660ac439c8377000e011442684b90d7905ce35d8415006e051402980a902e61a747b646bb806e051c01b8053082a129c0a286831e123dbc7aa96031ed6392c2e2821f0bce1894451814110362a420b9c1050b3e05cc244890a8d73111c0ea46758cea00da20ac6b9006e014c20a8675028a1a747b88683028a3a7c7b782b51e121aec24e814702623da47258ed704f610640b696a28d773a7c7b782b51eaa051ca018e4b0fde20f436344158d7200dc0a280530d063a7c20a8f6e864f0ad40218326882b0ad40a28f091ed6087c0988ed7082a12740a38f691c9605b413d9322882b3dac20a8f548d7300dc0a2852d80ba3db2109c2ad056a3caa0c3cf15056a3a5a01bcf67006e03760a18e4a806f3d9c01b80dd2f4e04f4096802b262a457402e93ed0425037602980d70ef63d9c01b813d025a1294015931522ba01749f6821300564fb471b80dc806f3d9c015938700ba04b4a0e96e327da04f4725821300a64e1c3418f6700ba04b4a0e802b27da04f4b718e4b0a5a29a480b81872096085401b86b7271114b6296938520964e249a885e708ca1bbc94d44d9809200b407e96a08677014c3bd80d70ba608fc341810509120cec45d8273053a00dc4b5898281af1aec02e86b880e312947b48f6b1eca012401784a1091640ec7aa8071045e1cf2029c4d92f56035c24e80528b57113c0a2938889b313642d597ab283a3cca26cd7ab01ae014c25285ab25a6406c0218f332f5600ac09696e3058604f426c81fc8c5b130cad345ab81ae5eac02985ab028a129474f80d72f5616ac0a38e4b08320514316844f0d123d5415a804328061fbc3f5883d10960bd4139865f2e0a0052316c0d72f5616ac0a38e4b028a18b434482b50d8e20dc9ec94031ea91b1e3678f088c5b051422745abaf5621647b397ab01ae014c252805d05860b5c82585ab0c070ad434489508b57497c9ac87452541166614595668b272ac4ab089fd282e58aa1abc35726ed10a615682b52565100ea1481e18a125aba06bc429028a4b84214814501ae100c9c5941d02860b0c09e812d00ba392c0a28213094a0b5c0a2802b1c6e07849c293512712179c343851516ce17d4129804d2075100ebd4842883c304142cc81450056122438d95d50b26242c0f086c70df2100a214cf3301ae3dc47b68f670e9204c476b81411d7a16342618147094a3a7c01384291eca16ac2ffc49d1ea916ae0488e4b00ba3dbc23186d51e1223f441285ff1e3d10a62c684c300ba3dbc64d849d2a6215cc7aa96030b823dac8ac968688071c6c244952f0806537c2144415ac065ab210dc41504360bba285c50b0a4257aa17ec6872725035e3c180d70586050c0a2813d283a04b402e8e4b05fa16ac296ce3704250bf69169281229642fc29682fc8b571e0c02e80d70286392c1618145027a507409680dd04274e249bb929b22da438c92b848f004e131c1cf80910425037602e8143283a04b4725814501ba4e149c493510d0e05142f384650b2a4a6a06ece4b005618b40c38603006e4984951876b22ed035e79985ab01ae1e0c02e8f711ed23dbc7b28f670e9205040a381311d7a392c76b84c701224d1c74f84a11eaa) (q (ReplayFast.packedGroup 6 0x2ac461846bda6ee4b847b39385209647dc871846f270e5074af9814324ae04b47338e4b22da03ac01c86bc815b04c40a388471dae392c003946d10121fdc4df80ad065603844658f088713013c7b5866705560ae478f8639093a54fc18094291ee2235c7b480130382549c784875d071217143938c4b300230ca423c1311dae02440b6807f28d91bae0958edb02da0474b06838f072a0aac1808f228cf3053409a8eed08220fc408e960d071e1bac15583011dd1183e232832683971a1c263802705be3c1c2e2821f089621a441088330faa0fd40e5862b1e861c543a8828b2de63d8a0b9c02f285206ec143850915060b6c1a681728b87171410f88a50895149e20797eb084a149c80f90c325f610244919687004e29ea293d41d09aa5fac33395f30922149c353832d2cee5c6c2bd920f2eee179c5fd457b8d4e0cb414c86610dee050cbeb87568a4f4ddc9c290e324ae15ec73344259ece3cdc7518f811d823dcc53684972d0e179c0138f7f10da21cc438887509be218c459886f0fe2112c2e085c530423c3479189e30dde19e4b06860f0ac6149a207c5c3081e10940a291c2884b57cc14c81450922223c8f2440f8b8602643338f55192e3a747778f310d4e125c2d18f5b09661244b978847052608dcb338313084a103c05d82dc908f3d54353972f1e863d7475d8f571e0e171447e8f1d0c7260847b1984d2aaa15fc42345c38b8621ec44981452399224e43d941d08ca05148428fd5238e466401384c714f65a1a43dd41d2be60a640a28491111e21ec8fd488f8d4e224c259487b9c1242248fa857b2339170e06f84211e663cd479d8e9b1d6e179cb438027098e21b4439887110c622cc437844b0b82170c79c888f2a6221ec723488f8d061a8c338875d1c8d170e24b8f328843037c18e8ef11df23bcc7588497111d0c7606f831d1ed63a9c7628f770d4e125c0218027098e3e24aa5886d2e5e20b44318f4d08961704c10865f1e4e0a4c3598f10863b037c33384210d4e125c2d184b309225cbc2e18a95111e21b47488ec31d7220b454b831d1d652a5e24b8ec30d4e199c149802f2a9e068c1cb97111d95170e35385a30966179c3338ea11e8e5a1c436882d15263c8437786b30d0a3c2c2e18f7c95273dd435386671525223e01386a7098e2a544368863089617042e2865f0526223a54ad687178a3a92447c6a70bce3c3c74b972910da20b4431844b0b82608432f86271e0209cc44785dd8d0a1bba210c5e701be199c74f8ebd1eca122cb4384c7004e21b4431844b0b82171478482930fae3dc446b84210d0a307437785dd2f6254fc78f431d8d663ad431c982105020c747654a938c7260841408f7d063b0c740d1971094f721b42e28a7a952305148f74a8f951e051490e4a8f95162a360a291ce951711944228145257a48247f291a721262a26b438029098e456253dc8630895297e23684691b410b2e79282cb1e5914b6075852c93fb3d940a291f493bb50747e849b582963e924d8d23924465dac89549af837602d4a4d49ad850254fc181863687b30f6454181f2935722cc26c46df85560ae436f498f8d4a53d2402c697127d109e3a988048623109c15f831093030b14217497bb0961aca4bcc5c511f925ae7a38ed90ed63c824b1c32b137d19f6208867d2375253e9048f79028a4e8249ed1a7028a3c4a498c1912dda02aa211c4230631249e0a590c483db03a40f64159829e05623a3c4d10e8d24961ad96c891ab08dc017967d04fa5f94a4d48b191aa3c4402188b092231d242d2855a921f0584991490ba5aa4d7c949884d2491211e7838f571eba211c75d460185f63c1c7ae8ebb1e863a7478e842b004a0cac15c88fd03622c8441786011ad110ae2158e9c8397072c79848ffa8363ba247ec6b32dde1872458d337255e46143b590fc88573d0c78386b31e39108e2158422909b087c42648ad826e462a44bc5dd057a5492447cead1e2e506c79648819b760ad472b47b79f1a54ec3db479d8f3a369242bc1bb050e1ecc331874d29d121360d88275206520d611487ac90470ad415692be82ef05dc15a82ad2575203e1268a5e8fcf1f9c07780eb21291f9e87b80e724151f6601981bb28522a0c28496e30aa7154caa847b18272590a3d6c01f09ed1e8e3ae84448f433d2413d8f0c8f071e0c6fb479d9b1e57fc6c8479b851a4fbc3cb81392ba51e5e14686628f2b136c79141fb850e5954a14959703f61c8c20294b08a6f1c6c3ec4261872a058429b87e92af6002400382608f231fa4403882d29a60462364c7430d911e0e1878e30866f0c3c7e04127806a50a40fd8337024d1dfe35080788dcb08943724767a55a460c9b2926b027a050c01f90fb0ed630d239ed30b05724a1a39cc2792b09146e0488025065651b440487f70162146c055471d9ffa469c85495b7226d1c461fc953905911be60b0957f2b691b5607787b08d8f008400f90a88d7b089429646bb8042007c851467582c25f0a323c32b139d171e352972e8b870a4c3a486a5086e1f5c3e58f4f0622175c2d9d82b0e4916beab996f52935163e61a8ec31e1e3c943b58edc8af703ac9f44567a55e0ae49db453987e22322296c09106561fd2278c7670e3a03ac84244d9857253b225cd527085d114629c80ef0b65113e0e0826a868f5084a29433b8c8e20ba183d5c30062) (ReplayFast.packedGroup 6 0x18204ec14502e6121c61685a3092a125c0688141013903463338ea11d3a3a9444d8eac813b121c2d184b30d5a125c24a8c2d028a199c04e8f571ec63d6c798875d0afe0ad45a696d31829027624385a309661a7c0a28f79090e168c259869f092e125461681450cce027411f802f2df652845fc85d93026051cbd08131033a06940fc80d10b82175450384c7004e141c225855909ae2184369886b0ee257b43be8f8e813b168c24b8147013a04c47638029098e3e2cb94886d1caa3b843ef8962813b199c787809d1e2e137c2bf838c82e705144fe8e9f0282051401b8ebd02e63c240ab8f6c82e705142638f6d028a009c01b97070d42392c195817303971fec3fc883310ce1acc225981f1e3d05ce4df87ce815b02b40b981cb241e3bd4901846f241e3f7c2078e0d084a5ab412191c9108a4682207d20f081e109624a91e8881f5a1cb56887523921fc4b2e95992369072e0e58173015a1254bf541cb82e602b433381cb081e04f4212906521fa4e7c73f80eb003e00e4ab587db27b2500404192fb0556159c9fe953f2769109624a813d084a10b472f90dd208220d496b442d885a5ab47d790570c36370a216d0c325da186c71f4425827a211424897d70e4e0a642bd86a72e36197a207cea31b4612547c08f592e4e090c43a8f0d0fe24f844f18f82839705cc05681cb027a04b424a8143081e41949b390fd273e461402180910d2a4ebc2cb84d5098e009c4c9842525f6500c3f487eb0fbe212c27f442580b62114b2e88b0881f02b40e596730286199c09e849502e61354207842521ba4d7482092d7098e0ad44a39369051a0b5a212c1730bce109434396ad1f5e415c08a9031004e170c2ca8921201510960b9852725f9103e24a95f326d257ccb2e8845028604b409e805b20ce49bc45f8e55230e237495841cb815a05cc7518f73039660cc7ac812b1db61a5418ec4971efd072e0b98f73015a072c23d842c839705cc7c08ea31eb25ab42128f8282e702b40b981cb081e0c7421e920708e2384221ec47308de382a18ec1390296125c2088495063a47b47f19091059e485a18ec14b092a04e42088497063a10f435e8fd908d23f7235ec2b50d7a11a484595ff24091af684395ff23d510f68e384692385103e24a840e88431d24b79440f8842072c20791ed240e384421e814b212110f6baf843c881f072c0a5842103961eb435e82df081e2a2c54847ad9fb23f747cf861b1b651af635e8e07210e20d48e146bdad5a471c701861b210910860e581390822125421091ed1fc6481c34a843d892e485a210c1cb029612540a7802b0842507420793ed0d0e10f4b8c85e71fae16547e9443da33621348d74421892a0c7421091ef2d5a3f92210c14b092a2a3c8e1431d8296125416f95f3151e2a420e5cef91de611bc74a8ef903963bacb568253892a3bba0e5c4951df23a54777968710ea1fc4a0781cb026a0fc424b8ef683973bbc2108efa82e705140a08172831b500c3f5884b039505ce056818d02e6094c18e8da108e63dda18ec253063a11c46d3431d88de094a174c039087a527a129c49504a63b147bb86bd1b4d094e1298ea11d22363430d8e9c84a70ba4b5682531e690ba67988d9d106a3aea129d4fd1d6e186c6cc4173831a02b424a81731d4e3cec06f84951eba500c3f5884b1eee072eaf682e882e702b424a818d01be125433381cb1d423a6c7488e9d0d0e179c01384c70b863a5c7548173092e3a6454a88cf118d072e24a81cb1e6a5ab47ab41cb892a168c33382531e623aec15a86871ebe072c24b81731eb60b5c4a8894b0d460c72129d4fd081e3cf20c6c0ad031a094c7628f771b4e125435ecf5d2ebe0ba2129c25314be12546ce84751ead18ce24a8e9c8c3700fc4214253892a168c3338491092e5f5c259898504a626242f38f571eb60c762bf8f6284a759dc12986330c35063605682df092a06342078ea8831b02b424a82df0d7a063411b80ad092a168c33387ad08c2125cbeb93332d560c7402685f5127a3d5c2f3967f134d24f623487151eb615fc4cd47ad815a125416f87ad081e253a3d6c0ad092a0b7c20780ad031a00bc11b84951ebe3b1c02193c7004e131c436887510c61fc44fd844a831b02b424a82df031a1af62078f90831b02b424a80df03190c767b184691ef90636056849505be103c056894f092a46947af893d15123b1a056c0ad1ece47dc09e80ad270a4ddc0c68e6708ea412c01c90e329ca1f6c9ec94010d79063605691f71ece00ac0c68036815b02b4778814b23ea3f6c844831d23f63f6c8e294fd23ca0ad41c4c139082257fc24e91f8863b42248fd91f5063a382401c847501d6007ca7287dd02721f7cbc18410863b57cc8fe40ad8282051475e8e9f1eca3dac18e80ad1e6600dc6cf822908ea1eb2056ce9f1ed63d9475e80ad1eda0e246cf803908ea53943ed93d901060aac15c8a78871302b474f8f6d05263d9475e8667093a00bc11b8f69131e131c7b888d70b260e243ae89532da626ca056ce9f1ed63d9475e8f09004a02b46cf849d08ea03ac7b4847d28f102b675e8e9f1eda3c240128f65009e12747b484c7071202b218ecf6b1eca3a7c7aa94fd1e663db418e8f54914b1a14a78489382963db243dc319068e0c52393c84509aa110c87f93a1108a131c74080eb24de4eec2e2871513ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300211ccf83001b02b4006823906d60b122a8c2af16790dae24a836a873b11c41744389843a46721b5c14b06d63f6c8e282b5071242221b5c495022638248fa814b2112043407584c723fa052c844814f1c9621148ce832b053218844e781df13ad0b1611c839d06d63f541628fd91fba15440a584971f3e3f8426f864d1b66043423580eb13d64d2c203464d82963e7c01581390822053c7eb8fe5283a4fb47e8830f1fa515462438db302963e7c24b8fe1118221d43f2812f1fca08744ee436b858a0dac24b814b027210443268551096615f42d085550cf258cc23191eb00a647ca33cd085210e423c84b82b5008608f22a8c64d0d3e1542326d1c723ce422c4d292048aa3154423191ee8c7f009c2638091285e112a2a8d0930122486406091ee86d71184243849706d6382c8e386e9233e5074904436b82961544a0e863f06d64214374908286d7008c26382e901d6472c0b9836a8c7f052c2a8941d029e381c6e78e0f1c0a37fc01384c72bda0cac43687df137e0daa2a8ce130aa24214843809d211d154617491ce873b08e416288a7092e0e747ec8fdd1f3e3f842a8861b1fc91546243975f1b650e7624b86670aa2055c1ce861b8532223a0abc6ad0966229c015824506de055c03b45518d5a125c0a788a7108a1184243839d0532570caa7801d002604e449c84110aa2381c8f3908706ce47aa2a8c5511c16422c8cf91d901ee46ca2a8c5510ace373c84780a7212d159e0218091018230d43b591b68aa337fc8d1836721050e7690488a7108a384c84992190d8e0d9c1b542c59fb647d48f2839d0aa2471415a856723fa053c23194030fd21fbc3f5882d10c620f4425861b2bee17940a58463005642241628027098e08fc225919d0b821d1438f91b08acf382423585668aa3010c8fa85511c1211ac8fe86a10296422408680eb13de1cd4a724621a33a053c725813904f219fc8d84551908a59740a7919d236204e40a58e4b08221dac844439d9fb6479402191f508c215442b3839d23f90b167259089004e131c22585c10e3e19348d882c50e8a09dc12e97512339186e72591c50d061a749008a710d9e22748ce8f5323610e76015814f1c9604e40a5941d27da0e722b3d1c51fb63824174814b211115468fe95f309190e7684491b108221dac8ce42399de2125411c8ef308c63bba11cce951de208e477d84951de2125c77b8ef31dde010cb94886d10ea20b43f8839d1dd6159c6c9975f0aa204d4758439d873a3bc22b3cef10d3e199c12296d700ee12cc773945d04e60a0447f42399d2a3bcc77884791dde3bec11c8eeb073b125c04e8ef684733bc434f84791dde121c6c985670dbe174c86b823905261d244ce839c8acf3bc42438d93004611e47778ef31dce159c77b972910da21d4403882d10c61f943f8861b0cf23ac230dcef1098e04bc22585c1039a608447f4567892e3bc20abc04d00966054218400d828a003423080ad02ae168c44180ad001a159c0ab4603892a17562ea8da108ce3d5a2eac47108c636722cbc2b505723c622c7cd9508d63c1a2b3c94f092a149e2318f5e89ff118c783443d88c63d6a0abce9f1eca055c2388d9e871b188478f41579eca118401b97dd1d7a118c7aa931902623c2476b8f6d2e0e392c28d8376801b051400640d18d120bd2006c0ad01a20504006409dafa2500a006c09d001a12541c681571d423a4474e849714e5055e1c681570b46199c24b843d0d3e174c32e865f0e92512c14382d709fe3cd43018f7c89ff13fc15a82e912a21a2476544ff9e72391c78c875d0afe0ae45af443d892e0e3424a8f79087a3aec75b8a1309cb518ca4f443d85d23cf21c6c157092a36346d08d991b3a0ad424b8da51b5257b434f85d310e6197445987490879055e24a849709ca055c7508e9b1d223a747528e971182087443a87e5025d055e272849702ae13d42fe8131071913d679c86e91e1d139624b8d8d1b42363c6d28d951b32009415a84c71b5212546ce95ed10da21cc43188b308961704328843d9b5a10b634494ec881f3cd43748f0a871b3b4c3748ece82af3adc3748eb2801b027424b800d02ae04c47548f791b523e2c770895d1d8e0d9e07584c702e7024421e9578801b02742d18497028e4cac0068ea11d2236345398e9c801b05cc01c85a30d5a12cc24b932b071a103c0068ebf1eae3dd41b381311db10d9e3568117012225acb53982105020d9a006c5a30d5a12cc995838d08f6125c207800d085a12440988ed48923137caf6887110de04c47578ee501d6131c2bf852888f719443a4863f0e0510b624b81311db900360068eb9186a3d0c04880c0801b008401c800d085a3aec19584c7012226fc21ed56528d910b60b684df2bda029c43688710fbe22342b7875b085a3b2c0759782885b10dcc33400d822e3b0c2c7832b098e02441408637137e06bc006440f9e0e3acc7878f0b09be57b4075801f098e21b4438886310de112c29485c10afe189c78b438d892e3d7c7638f8b1ef23c4c72a95ed01d60cac263886d0fbe000a0b9c5a3092e4cac6d08d8f1b3a36946ca95ed12ba131c4368da9105a218c119844b1b36170435998211b2d03460a08e9f015a02746cf80391eca3af4075801f01a201843ed93d901060ae478f80eb003e01843ee8863098e112c2728f6c81a33a7c01c8f3309ea) (ReplayFast.packedGroup 6 0x3f674f812f0d423d54021846301fa3c7c0d895bf032b09cc13c96b91c9504be0b081e881fb3d543508c9b1d3e327c33386390e1a56542548f710e861614a2f84cf2a8613742ba85710aee57ac09a88751dae1fc40b0960d149619b452240a99e123d9475e80e91eda1a8426380a91e3e034cb978e4a81a70cac19d86b28153131c01280e90c7221e47b88e4b036a0cac24e80031eaa118c0e540979d3e326c7b28c9f0cce3dac069846f025e03f479982b52d5a3d540ca8f6d012e04d478f814d0229025e027802f11325954a148287012e101454189af015106567998f6519363a7c64f8ebd01d2531c76b8f6d032a069616b88e50276062c7258417126a250a0cac8992caa0e9c071412f9ed63d942378e9f0316367c249802301de51e4475816103d2043208ace4b1dae05841ca8791010903f60698e9f01fa3db4149804f005e08dc7b288cb01c204544d78f1f0572031c7b88585026a04bc09fc14d1c9504be20d8ed702c20e540ca88131022201c9ec89c9023104567b28ebd298e3b5c09d8ebd004e3d94263804f1196038414982371ed611bc72588d51e3e0ae4081844b0b8207d411d86f50cc5040e263886910ce20cc3fc95750006002c12e83bb04c503f67b58f6508de3a7c7aa9687008621d43f88f6d015a020cb7e8f1e80d301a43f540d39ed63a7c7b28f0908de171401480d31e661a1c193821f1eaa12747b4816b307e16043f487ef0fda218c3ea888d0896140c31540d39eda3c240148f6b0b8a3d942378e9f01a6392c0a68f651d7a131c22588670ff203de1fb813b1dad034e7b580d31e3e25e43598ebd1062202c09a982d1dad034e7b58f6508de17140698f550c7212747b888d71ed21a142c2841b02d61d743d296f911b5034e7b5968710da21cc41687d50d663c7c31c8f7111ae1a1431140adad0e518cacc4065815a003407e812f00ca3f7c069941d2421034e06991c9240646840d38e0d005659cc07b8273026e040a07bd20301a647248d081a71c1a00ac8ed827b020603dc099908c820712548f4804324224fb48da8497036248341f895be81ef476c8d092030146131c19584d5092a47a423186e91c1a121c34b8b8e81a7480c24a8845114e47a48d0908d00861354bbb846301a60a540f28e0d021a04dc07589d70822024431f81cd03a21fd2069c8a72eee423442291a12406476c19592112be60a64706810d01d6275c4f082792aaa60848da4065815a003407e812f00ca034c82b901f027a199c26a811520ce1a7c161900b05ae0abc4a340d38cce03dca0e949305ae034c9d0813d25fa04fc87f40d38066507409e8c2d092a121c11f94a12df6125c5fc8a47034a034cc0993a109aa27e428384090a02284207bc0f70206079c9768e730dd21254be441e7820603dc09e81e72186069c6ef41e7828603dc081849703ce04f426a866704720ba434f849505860b5c14d82b5098e5f245a5429ba5ae38fc233829a85d34bf409fc13f08e23a0211cc49703ce118423c82390d3e0b0c14d82e91cbe38c4021954b30960e7a14dd2d71c7207f4942897b2a9508e674086e925f9079e97c8e7d034f11c4374413f85d23a02081c13d092a04b424b813f092e04b424a8c2d027a069c86e90c321f642040819102834f121c09e81430d2e125c0968495185a00ac07b84d503ce08e434f84b30afa069c26397e70bb2587c8b2805326d908e697e9369230e4eec081c2b50086040a0f3cc3526ca131c1958463171d03de09e812d092e03da09fd2ed21de4d749ce89a522f1040e2bf823c81ef48c4851926b268e44c2032c0ad001a03f4097813d092a125c14d806520823ebc82b8dc32ebe418a032c29b0d5a211409e80651ce643bc93186bb2742050c1619329025a4a9407b917880cb0a6c3568497108a125409e80652b86050c161801d025a04fc01c81e7047243ec86990b30206420211cc0eb098e11c43b382c5118208e2162c86d10ea1f7c43187e5000653e422541e7a146131c0f340658536125c4228495027a3a0401c86bb21fe4da493793b101d611ac26f97290a8621b44388875105a218c43787e5089614a403281cd0afe0854a0d93bb256209fc355429b8d5a121c1228a47096508e698b9165061e4a520f3c6bb214649ac89880eb02e504fe6ef8e230f06393a097d377209647dc09f812f25c200dc733839d027a438a097c13d0226399c01c90e3108a495c9c386a102860b0c725812d025d04fe8fb904b027a4d449bb90e3027e4b8401b8e6708d60ba209fd35126ee13541ab8463270e57cc350941d02860a6424682c324ae392c5898279253504be94d812b8ed645b207ec00d01fa12547b340fd801a3dcc77a8ea3015a3d640978f8303ce3cdc07e8da308d6527c37487e91e1a20b42e9803502563b6c01184f7042a04fcacb87951e9103f67b3869f1eb23dcc6168487005a03f414d8f872fce3dfc34485d908c656ba0f3cf671eb23dcc0f384971b463dfc460886d10ea201c3f88239014e3e1a11ccf67092e3dfc22e86eb1e91079e24397dc825f00347ac8f731d463d9c0568ec10472368c235801f05d23cdc7c184972dae3dfc78688c110da21d441688630fca04bc0f396cd0895079e7b385c1039a60840f34239801a3d647b98ef51ece02b43338c2d090e3e1c11c869f05365b3426a8f7f08c6137c3ae8bf70ec6)) (q (ReplayFast.packedGroup 6 0x21a0c9d7031f223d7c02193c710e23b1c7c5886f01d2131c2c095f482f70b7c0358237005e09f40dd85af29360c6418986cb06f2093c1ff94ea81e3179c3778f28812b013c032809501e23a8474b8d8d092a125c74e872f1d4903c60bd80f11b42180c20740f182f6064c0778495092e03c401085d52f2e13d20c9cd99092a125c6ce8da50baa02720bdc17b1d423634319846b092e3a9426f88c110e221bc44683f32eaa3a4c26381351d2105ee0bd81931b423c2c35384971eea4cf40b587e9105a074479095850d6609ccb5c867283a34cf43f6888d02d618e47be85832be1064e0bd8495032506a60b08edc83271a9c0c9849701e200842ea819781de062c33397972ada51e47ad87db02c24f6443581ef1dba4f84acc964d026a3c94337810d0c720a040d189fe8327367424b8da50baa433a0c6cd9d2c1e02a46d393c710e221d444687f1092e36940b58d852c1a36b415c86391b2d05ee7548f79092e36a48168f8a81e3163c0e88f06815302a46ce84751eb902a623584691b4d02560278065015205ec24380951d3603c4082c4951d421a7c24b8ea50b02199c74e846309be0414756841d0d121d745e5977d184d041624b85a10e92300c9a5855a81e33aa404ac49502f608e415882b5090e1a7c24b805b0cce06346528ca11e163d5c7ba93e102d61fa43f787ed0fbe201c40d882d107a523c08288791e8e105c13d94c504360bbc34482171efa16843a486510b82156c26185cd03223afc09a8ed92e4a02541c980f0831b125c0c681a90d12064c7b18f8f08c602720c9c69f092e16843a486510ab61704261934b05a605acc1f85810fda523c0cb819308260bb43e58641156e143c55142d39eb610f42f682d28353063415a869f0cce0ba40d48f5b1ec6107417341a9856a199c9f087e90fde1fac416883d10965314b9481a910f230d2174c69f031616843a4856b0ca2156c13985c109860ba47ad816b0b022914b518b5d0686105c09d8f4285d34f844f987e90fda104c431888d0f8e1d6c169816b0b0215b2169c43d0052112a158c495092e3ce479a8f31123e433a11cc4951ef23cf410cc4971ebe149c04e8f8a831b3c1c27f809d1e1d05ee0bd8e9b1d2e1254753821f0d0e3a8474e84690b8a117c24b8ea482f705ec7bb8f351e161a1c10f8f7904760ad402194030d6e1fbc139827b107a3d1c17b8751083a5bcc7be417b831a086424a818d0472098c34382b51e0e037c10f85c50562262c4c38945123a1a8c32a870702f6209c7b142b1892e12b42558f5b0b022662131c4951e6108e60fa818d88c604fc0c68f3a833353f479e413fa19e53f407fc4971e7102a602780650316199c16f806b0152320407f8487092a1ab41228077034a0d7c1a683590d7d03fe74b8ea11d4e125474e846901fe3a4424b8ea5152a21c44469755026a3a4a07fc0251d423a9c23485c5098e112c430886b092e2a52054c04f00ca02a4016813f090e1254356824506de01dc02680ff263904fe11c81991eee3c2c1318f211ef204fc1584239892a3d7c353972f092e3d6c78382b11e863c7417d92eb026a3b520ccc2390d4e5cbc24b804305620b4c1748f4d1f12066479342e988c60a54436882d219e30d43598f2485a73c447808f0f052a0ae40b5878485631a9c14098210e1a5c6c3a685b52e2a0afc09a94ca853709e49684239892e286c7c885b71f1507468678f0e8153013c032818b0cce02a424384950d5a091403b9843034b10c41c5931c8153013c0328239015207d4353849503a25cbc0d241d19eba125c7ad86a70cce18e4c10870d1ec602bcb3b874d09560442054c065009e08e4054829b03a2069214dc4970d4e113414098210e1a1d342da82ab27c21fac42582951f12037c867429588d25a1a054c065009e02a411ccf771e1608e4790823b04c706c415c80430bce3de424b8f7502d656fcb0682730fde553c4598c871ef908e611c823b892a3d5a11ccf770cce11347bc86a7092e18e4c10870d15263dd47be96770e9a04420fac4951ebd074605486a72e5d06960278065034a12547ae842b0c023c1c75d8f431e3a20bc40e85ba834b125c0d281d11d8a3d3479381eb81d2131c06941d18052118cb4385c510da218c867844b098e3b0a0d2cf111e1e05ac2db419984f2616209fc6a710f102a6231924f1f223b1c5448f12809f019474f8f6501523ccc0278d9f022b00e404bc195293d013e0278e9f1e660ad404b8667027e0ac478f81150672535c7b64115856a04d408a413f9eca3a7c7998ebd01d203f476b8f6d1ea60692027cf331eca3a7c784804f1b3e04be01c949f01de008410e9546809f3c2479980971eca3a7c0e8812f2ba21fa43f68f6d105a523c1cf8f1f027e3d54240804f093a0c947b480e10b025ecc0cc8f71082e0b4c725413f825e3db4ae887e90fd6212c3f7883d10c600a415a84632e523da40f594c5027d07ae34186891ee254c4160858c83cf130c22541d19e123a7c7998f6503a23c7c13a87452b0a3d540b5837683a33c2475e80e91d3e3ccc15a8667098e03f476b8f6d0566392c19580030fe64f64c1f94030bfe3da20e6c0390572072e041819583d61faa054c065015234ac04b40fd82c20fdc56280848153019404b8f651d3e3c240548f6d0d4204bc07e81cb1e3e0654ac241cb8c7212740dac0791ee1) (q (ReplayFast.packedGroup 6 0x8e4a7e8069049f125470e42399c3240b424b923280d303bc98d949f08ea01a20cac24d14ce124c51f891c820b025c0158195029e0414b398139092a052c9f6827304723c44127935f265a45f487988dd254d093e11d824f0fd2500cae8816122cd093e3ef882d073e42d41fb91448477431ca639152847308e411d824f056a1a1c10f8d0d1215093e86081fd12f24a0a11dc23b056a1a1ca7e821f109a4c8c0b0913c847707f411d90bd12f249fa11dc29510da20b435990af298e44ea11cc239245e5c64924423984721a1ca7e89b08473449ca639098820b041410cd37b0432052c8734219a5ca0ad407e813922e104160a78e4b020a4b7c92a82b50d0e08e2082c14f1c96086415a8687020a08e610f827b298a478c41c8009110d04160a58104843704e489642199c9648b42e2846f0d1607be01480e90656131c225942d0005065604b81ef2ce604e424a814b029e09cc1528255032a4e9c97982b50d0e39549b0841713e506560ca9309042f0ad488380fd231d065610b8219056a1a1c10f94fd0329086610c886d052a4b6a10cc7df22aa0fdc3a74217a46a53f492841efa726199c35a844324ba4b9c34385c51341074615a821d293e105c13d8d348353390c96c872f092e4c0a0ccc161012224c20cac90f22d104fe0b5983f2afa3fea04bc0972be6052c09f8195031604348278dbf20923fcc2498fab0b8a101c42081a8827f57cc09f8195acc2186a09fd5f30316052c0868493033204fc8708335147e23aa09fc14b03a204e40108039027e11d4a0681950fba0584431888520fd0746249818b021a39ac6ed80e9098e28fc2e289e9108227b20ccc14b24aa041609c8104832f37cc6ed816101d200941958091015224c429e83b70c61025e04b905d032e0664221961b035204e445381d11b8e3f2c7d980ef08e218fa0e8c1970332110cb0d81a90316229c0868dc901de11d4b3089ec8353062c8278dbf2092124c112847501de2a94a1189ec8333065c7f98f111fea36d445380ef08ea3e84b0d81390c7e3ef20cbc2df00b604e40a583212c3641bc7e68fb508de03a431f4097812e065c09c8199274e229c87a917f1cf211ccadb4199832e04e40c588a7021a066422188a703523a2c883918f039711c4adb41a9835203bc2e288f0835337f4a638de48333229c09c8f110316066423a871c833337b4a638dd0832f064c9be4195af0a11d4a3c41938272052c0c6d0e9298e45ca09fce6b21ce45c451f95b6820b427ca63912c81bf38bc89f80ef00425ee2054c0e90c8d025eb2e814f0296025c33992a92f7a02a478888fd21e502a687a897924cd027694c826122d5025e015807b04e6052c09c814f2cba0b7c04b8495013a463ca639106813b027472a80a9283625e441790df10960a52054d0a9298e44da04ec74f298e451a04bce4b253e4e4c92e897921d1025601c81ca80d712547ac404f809e3dcc7518f6700ca01ac7bf816b092a3d64021846328a901ae24b8f66809f0194027809500d6025c7508d8d092a125c74e802325863a9204bc0df00d6062c33380a9092e025c6d08f351eea0ad4a4f816b0fd651d4425809d1eee005434f8495116e17540118f4730a6597c20b8ebf042a00d4acb82d701e32404a648942813b5c9c11d409780d602a424b8495012e583c2ea809c8153037cb6b849701be0a4c353806b0cce03c40d180a91efa3ddcb858f748153125405440f185261082054c6a701520634011819681bf3aa424a80de813b02748678f39032a500a04ecd99013a369204bd60f1b3a025c79840df9ef201ac24b80df1b3a40b47ad40df8baa433c7c540b3ad861904a4d406b80d602cc24380df1d36041475480df892a062c03580b3090e037c2e9869f047e2a9c45b80f105620ad424b86671ea60b5c017813f1eae3c847ba8f47008605ac13b9741280e3b640d7817b826a292209fc69f056a04fc24b818b087a05ac2f887532ac6197209fcb5314d60bb459e40f18d3e10fc3da865c81bf12547bc821900d63cf2059c06b005e02cc74d8ea9092a3a9c750846f0d0e199c74e85e7092e3a9454a84df10e622cc4638e9903760a1c2ec8397186e12b49a640b380d602cc79a84951eee3d5c06f96ac8167125405940bb82d606a2059c0b300d6037c24b80f101763cc47ae8f5b0d0e60fc2c087ef10ee26642d08f63083a1c543ae87a481e31a0c35180bb1e623d747ad8f63307e160420e87150eba1fbc43b87a4817703c4a7e80ba81e304fc79d40b3892a01ac0598f90817702747c440b383323d7a035c02f0cce08dcb8180f101661a9c149849706320c4c1cb954f156a5df4155806b0b7a118405d817b1d3a3a94b888eac81773d5c7ba97111ef901ae14982370d4e0c4c18c83ff05be01ac65880150176608416e417b943e05ec7ad88a51ec505ee021968710ea1fc4043816b1f1e1a1438a86cc81673aa433380f101663de2078d703046e00bc24386ad06de5bec02681a481675c0c24b80df02f600bc3578593092e5c0c0598f5d1eb63d8c2c087152cf102ce3339703092e1abc017859301661a0c07890cf1f1102ce16f806b046e00bc0c5827d0b5e526c36586d10ee2477ca7983db080a0f4c4b380b308c20b647b1417bae0605ec0c981d11eba3e24793804302d6552c15c860883a33d7c02193c710ea1fc47948a1b0572) (ReplayFast.packedGroup 6 0x10dc31c89111e9e54c43e583170dfa16ca0cbc49900b90276032804f00e204e404e418d882e09ec177409d813a052c0c68197029e073410b8ddd21a207448604217842e086407381ea8433085c15a8df52bfe125c73a42179c7a45341d295e507f107360c5810d092a19cc24b8fc70302237c0e68ddd21e20d5487c80cb21e907360738df51cba0b3c73a4197a25e428471081612b6a039c04887e90fda1f7c403948f083e04640c883b5029e48f20c6c18d027245aa0c6ce6502c256d43f4814b100e5404870409d80d2062c333802b013a1254243813902ae125c0a5814f1f8e060434b818d056a574448089030fd20b5c40393ed032e200487a4197a4ca44bc39990a0831b052c86092ef25aa0b3c8a6409d8272052c0a790e122d6058492a818b0cce392c195818d25be0ad420b827b05b25a8c04e937d06861a0c38f828d2aaa282a0c6c02b2cba01ec139809c80e30194027813900e1044eb7f83ff10bd037e81682d280e301a4038814b029e037c0c5810d031a044c0cb80ef039a07ae0108039043a55220e6c1cd20fa11c410c41cda05a072c24b9150832f199c0cb81fd1bae37c444080fc832f065c07481cd052a105c0ca816b092e37e20e6cdef0432146c24b8e40832f37546e682b504f6105c0b081eb2b0a56cc6e98585051a15ac6f441138226065c08a8238832f386c70c82951bd906360c58495092e053c0c08197031a03bc46f816b02c207348a1418d831a03a446f816b02c237e20cbc18b03024fec33f801d032e03bc33a88de832f063407484c71bfa05cc744418d9b9a37642fd8de081bf04e40c5866701be052c08682e70642085c0c6814f1c960cac4739555067a1e6cc15851511c9037e0a582e70466392c0cb818d05320ba413c8e2f08e2037a119c2330319085e10b8dda832f09fc19082e703160434725818d0d42565438695550ab2065c10b832b098e2782174ce4b06420b9c0c5810d05d20cf41a2834b06f21b0437d94cb05f50c86bc283351bb50bee4ec89d307722742174c18b021a02a40cb821788e2085a173ce1f225a072c84f41eb852a03bc0748de4822703bc0748dd080e301a40c586670226125424396730272055c0a58497029e06040f5869f051a12cc16b85a10aaa51a43b78071056a250a038c07102d605848a84071945e2864263807083d7062c0c081eb1caa0ac4be1916908c6241a158c417056a058414a95b30a42241a0f5d2db22aa17ec982411380d2044c158813903d50b769ab8261893a4e3a0f5c1eb2e96145433382d714d2105c13082d9227e56143a2816b22c612748b742d98766062c0b089010496250a130d22504c244b20f5d22d2502053c725814b03d642fa158c1130296053c72582b10272105c15a82d905ba43a483f828d2b6615ac2c290ec85bb105c15a80e9098e0cac07e8195000605ac3f9916f27b21274a01916285b3427c07e912c8563053c725818b245a4b9c85f8029051a03a419581390ad6452c5388198822757cc089965d029e052c09c8e4b24ba4a7c874935711ba45ca097c16b22dd01a6034812f023e507482e411f825e047ca0e906e823f04bc422811f029e5074a498495204a1a1c821901108de26e208fc14f209e406c725868720a204e40a58fc51f565dac04883f720121fccb2a93d5023d0a5620b8161032909f6011823b88e6061210cc18b02c2531c6ea802309e251e2082c1390296085c0828e652b6e45aa082c217298e041415582b9031a50a489f42179bb641fcbc280232f7104be422812f0272052ca0e8495043208ec10b93a6847708ec9784219843209f414a846526c10a56b56936084fb0ad4a7e916901fa437a10cd2f3035343240d3d4c722a904be4228219029e392c422812f056a1a1c0d3937d0272052c8b590e102c25cfc04895d125321fa41a09654834f50740c94195a9865742097d2df0272052c85f94c7229504166f9907f007214fcc2940978b021d7a034c18b012e01a4082824d025e3c448118dc720b60874077814b021a2382097c105032a04bc6e08ff50486125481f412f820a093409781a7043e052c0c5810d11c203bc0748dae834f04bc0828db908ea17140a58fa503de053c0fe412f820a06546da8fed00465ed424a8ff0820b199c01581051e22416c09c814b1f963ecc1fb87fb20de20cc9f6876c820b00ac0829673029612540a78273025e40747fa903f0b8a14340d4412f825e069c13e8fa9052a40aa13ec4690b8a06a62f3821f0d0e189445188a1103621acb3a93c6834f40647d281fd08d217140f7412f9fda3fc47f7846f0d0e179c2ca8ffd27da3faa082d0491fe61714237814f1c9607bc0a58faa80d3025c082819500d23c440978e7725e200e410e8021293e1faca3a805f01ce052c879412f835204bc0d382b5056238cc983827c856309d43a295851cc205ac24e8e8684fb062c146814b021a378c07480fd1bf604dcb308e5304f627520d3c1a71d1506a624a81a880d3065403482b105b209f424a8e5d2fd25ab216cce3d0e3211cc12182252cbe4b5424e92ee85633884917931b004611cc27b427d88e61ba2034c19504fa0ac4a7e8069029e052c23785c505b207bc24a8dd885b3125472442b18052171423782b1007240b4a6787dd10c6112c26382d3892e249a158c14f03fa07bc0a58dd4852b171423781ee84fb)))) (q (q (ReplayFast.packedGroup 6 0x237a1ecc04b1f1a49f47b043d7825e06a204bc04b01d23b8c04b8f8c867705840b5918c83e700e40f9412f893204ba169d4110fd61fb4425948f294a142c0c842b3902e06420f9c21d2b02076a097d3871eda052c09741938b024e0a097c12f093243a2097c4fd05661354263802701d207cc0c9807d11da04bc169811702c214cc48442d3894622b416f8c35082e24d44b742b383e6531c25184c7004e04e4097918a83e707cc24b8f6c83e7127c7c5927d1ebd064e025819303e64c3a147c04b0272052c8ab94c7219507ce24c92e7032704140c981f30566229c09c828e8567012c9cb428f80960a3a158c04b029604e4147d109298e464a0f9c1930353012c7cb4193893204140c981a789323db209fc28f08450456189833b0631041602593b909324e1a07ec48707c1034e02593b88173126405c40b78072533a05ac4fd0fce03a46f3404b89fa01f40258064812b46bc8ea919b12f247b2038d655285206ec1ec83ba809713f403e804b03e610f4038809503e6034c15a81a9009602d41ed866709fa01f426a813e80e3199c05a807d012a0b5c05b81f301a60ad40d4804b07b613f408a806900e2174c14f814f01b229c40824095816e07cc06982b50352012c04a828d034e59cc6ef80fd1bed069e05b81f3009613f403e8069099201c208ad16d01fa438a05bc1f301a60ad40d4804b016a0f6c33384fd00fa0ac426a80b7022a04fe1eb90b3092a507486e87452145045627e84d507ae438a05bc1f30562012c06982b50352025405a83db0cce01f414682b3016e125cb398e7d027e377a05bc28d09fa135487183571c96399c07480b724ae09ec571811513ad034e0258095016a13f403e804f034e034c21e8e3f00565b8c22f40d3834e01f427e804f035202d415890c308124a1407481371246034c0fe42b180fa13f409c804e834f01f427e804f0352025405a866705624b8471d81a702b201c2158c07d09fa013c025828d012a02d4b398e3f05a620a403841a9809602d41ed866700fa07cc018814903520ac416b814b08be0ad423c848102c25b8448044818cce01f416b82b508f24504a0e91310e8a12548b2447980fa392c8b68475882e0b6222fc1fd250a453c03d892305720e540b08273036253eca03845f10610ac602581f300624fb20d4c13303e5012e05a866709fa01f40d482b503e60ac403480710066053c72a8417029611d40ac823f05ae11e4243807312865bec02593cc88f343a407e978688eb02540d481f30562052c7368de5027e114624b8e88856306a415a80b507b6199c27e807d056213541eb90fe856307cc0d482b5012a02d41ed866700fa4e1c74096730266052413991871caa058420b96a305b215841a184870561044e499811312590f5e27e80e9098e0f5a0d4c0b508a211d40a58139035111d605a92fc88bf202cc17445d8a2a0212228c0b51e7910f6a0e807087af251c08a88ec85a701a471f41a780d24b82097c0e9258d0456c2182db06b6043e1a5810e820b10fc4a140df82c204ba04dc4970135025608280df08e2008c05a84fd00fa03bc08a902d012a51e415582b902c2013c0d382d300e250a409c913a85a7125c97c41a780fa13f402780df283a0b4a06fc105016a13f403e8115009e4b9c97e80df0272069a06fc115016a037a10bc5d30d4227da0d2d3b52e4e4da205cc1a5042d02d60f98845016a04140f983d7114e008c07783db09fa016c08680b90d4e23d421e807d00e2135447684950a2510f62358735279d0f5e0f980b5020a0b4e077805b07b601f427e807124ae0084238902d28f24e0c0b0916d0266127408684d506ae12344f4410580fa13f403240b9816a016c1ed84fd03e602e442288a7021a114403e84fd00e21354c2888ec817307cc05a805b07b601f427e91fd2c6e4e1c0828070816b07cc42283db09fa0b4c0f988a70cce02e405a849500fa01940388ddf2f92388c07484c7298e37dc74081371c9e07bc06985c1304238c214ad3d5118a0a5205cc2d303e6229c03e84fd00ca01c405c8ddf1cfe388c23785c503de531c72781371bed02e6453965d03ca57cc87f80e9098e49bc05c92b085a70b4c03e84fd00e2399a169c1f32be601f427e8071270d07ce03e82d282af4f4c04240bd9062202cbbc40b981a6395205ac495090e055a059c68909b1026e01a84fd050e5954a1481bb07ae101454185d301660b6cb3581f306be0d3410680b5017a51f404d80b90db612bc28b440f82860a349f782c304d609bc34f812d2d36532c203d71b11690fceaf986a7065a5984b8d857a87b701f427e818b00c90f4eb6b81d087770a1cb2a94290376559c202855286eb1a0c1ba43b9a6362452162c01f0589080e1f2820286cf008c1b343a58052170a1ced41d0cfd02be3bd80ae8673160c19c43978be64dda1c5c59d0e8d0dd616f84be86df157403c42bd8da60dd20dfc1bf05790dae348805c86831f1430840af8cce02ba19dc00f0f7d0ce63449768866b0aac2c84327a896156a192c5ad086e1abc1739296862f6084140889685d35984beb42e78f9250943e542d389fa013a14ad3d927aa021c347811c834b1ab4016836f048a121c24a804d034a01da11cc3f123f108ce2d184b2842f091410b4219850224e210bc4870d5a125403b84b3034a168cc2141d18b461a9c98041cd8e92) (q (ReplayFast.packedGroup 6 0x64e05a8e8c825f1a9cb7b40dd8ac6114c44a85868077412c01d82df008e4e247338f6702ce4a6c2509351019e00fc096812f22da495c09e90e30ed603720b1d397019e4d5a077c0471cde033c72d406784f23c2201dc15f07b2019c7b3803b005647dc97084d5262a0d5c42784a52ce6392c2d881930406105c5e940679ece00ec9709315007b47dc9c4814909e61294725813325364e0cba0916c807700ec8fb8e6701de043426a835711d900ee7338f67262a4b848fb81491c96105c05180ef271211c40eb929b14ca04cc157847123ee392c20b80ef1aba35848b684db105e20c42929475291e2154a67806703220f3401e803b044e08740b186ed0665075ea0e828d24ae09ec10e80670fba1f8c40d883d03ae0bbc0d785e083af008410e81d72a360be2075c0eb21110f664ac83d887b75d7c7b443d9a62a21641ec42f38fbe20b4262400584520bcc002903285e70abc343822905e640cc41d800928ed0f660af92570942392c01b8f6725c2399c9a8812d027a0874235803f22da14b487141fb827a3d9a0afd04926ee049c0fd815f07b2053c7b243d9a4aa47d40238e651c963d940b3813902964a648b5871121c107ee9bb81451ec9057e4228f64824f4c54028cf65283a4ddc7b292df26fe49540a291f500a24a640938e650296213c09c90e11c960c3c8b54127873e505441b882f103a09d4157821d00421414426887d05de1a249bd85c1082e4e0472582a101b101467b2937724aa05148fa92df09e60a34252814b021a0c84028827b2e95014692a92df1cca08749bc937f13760934866856b0eee057c9c04035806a049c02881fa87af06041f043d39c5e56d489f436781a6438a19dd0890bfa47e2174c05d26f9090623384651d15030e2428101005a134c2cd97af2d6222e412080c285b3031401b42d387e2485a147d24b08ce388a11cc43f14e224ca083c4fb020e5a3a0f9c46d2a0505c6242810102e102d60cb8499016a4e1a0e8c583083a28c205ac4991126065c05a41cd8452089486490a9108a3b1a05ac49909463db49c380b521d205149c7802300b647f499f849f2e9906a624a8eba834f11cc99f4105892a3d6a05ac0b5093239b205ac499016902e679a80c51dd502d624f80b501724e1a06fc04322da02440b0957b29c21fa40d788072b2209ba069d3830e6645b2060c0912c5d02e67b693570086128c01b91fd21d24e3cabb978b0fd102d69c3849f1eda43a49ab965d108a04e40a78043253e497406991728137037c11c4097908a367a025c09b017200e414781a7012e012c2388023016a0304051813d1f0a3c5479f821d2c021f6c24b93d90f6d030605a80b90136025c08280c1028a0a3c0d3804b1d923d84baf82b2820b016c1478105034e025c025807d22024bfc7c280eb081e07ca060c495051d02d60d38097009602d409e80c0816b012c0d3828f0172125424b8471013600e405a910126d649c49d980eb098e0b1446040b5817211c405a828f012e041424b86a7034e012c0a282331f1a3b247b0836708f6124205ac105012e0a3c24b80b900b613f417481d107e602d204dc0b900b60a3c08281a7012e012c27e807d283a3e141e984711e7e0734764809b1e5612547b095230fd6212c24b81a8839b11c4082941d0072069c02594e50fb64f64a9a89f1010502e605c8097027a069c02580c182823e1205cc1a7009613f405c80c11d06135488084c71f0a012c0d392ff020a01f427982d70852251a060c097028a0a3c24a81a700963b247b08463039a3b8c04880c10567125c7c641cd8262025a05cc105034e012c05c8e832be63e1205cc097034e012c0a28dab051e025c08286a7092a08cc23081450b46125c0d384fd00fa02e40e680b5834e012c7c68ec91f263e6c7b084c70e2a02d2147c1a7009604142d580968353069c0258f612bda3e32082c105051e06a40d3c197034d0ac62e2821f1565069e24c9387034e0a3e0a28096825f211497040b7806e39a205ad7292b825a2204bc04b012e02dc909804b012e02dc8ff8497016a052c05b80970096486c8ff9095025e3854baf849523e104be04b804b016e425490f91ff016a04e401584950822053c9f6941d23e246a4231856681a71dac72540b58096025c05a8efc816f126404b805d23f902d624c8ef1012f0ac404b840901a604bc21e83d90292229c05a845f02c2012c741933b01de02dc20b82b2825f025c0a583d881a70ac404b840901a60f6414795f3029210f424a804b08be04bc99d428f8296025a0e5c41705b102d60259188812f102415880970396125c20482b1012e012c05a84fd021a0f6a0e5c04b21d645d40e58e6e812f025c20480d3051e213c0aa428f812e00ac06995f30562102403e814f051e0b4c9f682d7092e10241588097029e0b4c025807d03020cec48083e1055a160495b42d3809643ac8ba8e4b01d2058420b83d6812f0ac4169849708120ac404b44238dee16e2204c2b1084610f424a84970811117e02592fe887b012c9c4442382720f62204c04b276649f49b543d985620b4c24a849707b10b4e0258f6e8563065c069412f882e012c8c4870f05a64daa069c2b1025e034a16cc2ad05b10f5e0c888130fbe0fda158c3d7025e0ac204bc04b012e3b221f0c2df121a16843898a7c83e73a0c93881f325650f6e03e81810676) (ReplayFast.packedGroup 6 0x61e0a2925680a7014c784925d24ae051492b9259016a497c784919d030e48b4c1f87e9100e06540a5909e832b4674399821a830f49648ce80b524be495c78495f30532387caa792610b06082410d40538096014c7898f0b1e1e3c3405a8f15049e3b9c0c386a7306212546ca8f07267a1faca3a884b2e4e3c4424183f109c25b7c75980e130c9061e1278ee702d6012c78580b51e2a3c342cd807d1e06061cc1f87e90fde1fac3f68807107a212ca47828f1d661ccc767813b1e0a105c1a981951e2e039c3a48a5b0d463654783832f0cc23c441398452851f012c78580b51e2a093c7738f03307e1fb44468f0d09a604d4a098ecf0dce3c5a127cf0d0282012c78580c51b2a3acc78685fd02623b3a029c053049e49bc1478145234d0a3e029824f0096499c05a927924ea49bc91a983f0fd2201c1478e2702720fbc89b873321510a3e029824f24ea49bc147814b21510a3e1f8849524a1093e03e80b50632093c918926b24e20ad41478e23018a213c27991a1247e0b5c078c16b082e03c2147d27124620ad418c807d00b609f4788848309fe125416b828f1289093e05a824f24ee48dc18c859b092a053c1f4925324863c441608e29028a13cc8d482bb24510b060a590ab0bfa04e489c424f849e0b040a291988583093c16042078a96085426182070c9d0b0616080b50632166c03e8495029e0fa4788868704fa37fc70d8e1d081e11942f385951c2d0fa62418882858302d418c859b028a1254448919b23325c64788424f816a0c642cd807d0316093c09c8485109e13cc0c084b30d061a8c3b7843f058205ac48242c1a46644cc61a87a7244d093e05a8319049e3894919827d293e3c443f58483092a51d4425924d08ce1384b6f985301c21374b5890a4849f02d418c824f02720fa4160814b20f50fa60a59098858360fc3f487ed10c62234373814b1ba242b40118a5b0d464274a98941308ce0b02127c3e9049e4cf43f48807092a1ccc09c912a87d305ac1f8940f0fd2201c39981391bd90c66025807d24c602749344053809601f40299263013a02d49344053914e02d418c9279215249bc93a849524a20fa48d383f11c4e04e41ec913724f6160c02943f1804e119c99f43e9828a49ba18cc0b500fa57cc18c83e9068e46821f4c31907d2570c00986a7053202d403e954f028a053c09c89392382068c8d591a90d3610440c0942b07e2465c3ae839514590fa68d1814524d50c661f484952be60c64712926b249a04e423395b722650c660c583e92b86007435382992be602d403e816b0a2e38a4711859b2a9e186c09c91c11c56068c2418181065a108c2c183188a2f00e499f80e708c25fdc94743e98d4e0a64af988a7214a428c6e8954f2e5e0514856869b06aa420a18cca45149619a45214307ab8600443538299092e57cc422887b07d2147c18385172e2e0d7c18c4517892e249418cc6d902510c5609b94490e6204a43a996c7062a0c6410296dc8a271214be2450f843e295a286c1491869102e205915b05b5142e27996511ca9142602580b525e9141e16b84748a0759b419e83790631140610e818c868f575c0a1941d061a0a64353865f23821bdcb8d8757131e0d1c94b44ff8d3e0a3427f93ef0cc229bc45444ff8d3e1c7c2e8828d0cc24fbcbff83a104dd13de3ae8b6e89eb473c453909289e31a2420c8b4689db1aa437944e389ba5b7a26cc46700c512eeb8c8f3888af1194a3241698bce05a2222cd9704fa3c9a083c75d0d12111202bc71b05b2015c96684dd0976115c083982489ab36b478b86e908ce133e24a8f628993185cb938f4304f63c1a262ce4714b63cc2206c6a3081912fe3e5878929920cca206c28b2d7908361ff840d0f8d077635194292caa0a1c412850903ba1d2c39f94cb00da028410644af9166231a192c69f2d9d0c361868324895702d47bd44a389da51fa21bd5412e4d0e8639883a10ead0c96353870d30421bdc14086b12e2a1cc41ef8756861b125c14081bf0d4e1c34c1086f718de5f5c94b8437064a16b44c782bf0e1614d432580f92e2a0c340d6430185560ae41808f1e891b123479943039ed63d542fa85e716da0c0c569443d865610f224fc30f22e5124e01895c2892320cc3f7949e891b0ad4a4f95d12ab237cc01b83f0890350e4aaa8662889f113c36e425f9056097a23dc01f01ce56a420f4479816a4e5c9ab832f272511c62e5981a88d746748f2824323f5117e15a89f328061a0c3f4866110a25fe2229c2ef042a08ba056c46d01590aee15693e10fd6212c0218277082e429c4f9861f0c0d05a615c95bb2b31046eb7f87ca80c302d47b78f33280617fa020c467004600e402587dd0fd221b4030804127c205a4b6f80ed0576138a03fd4f702360aac03f443d9e1201f479982b5043a245c277893e88130a4c1408f090d663c7a1f9c49509a6125ca0980c282ef01f40bb873c877700bc10681bb0776166461543efb00e12142cd84d32f5e12cca28855a841b50a40dd85090036083416d423ba20e08ec8644313ad5a3912122d305293e4efa107c2b9250903f62c181ce81f71ab4122869906260c6407d81090a8a0ffc10780fc87c351641f7855a87b31214c0443cd89961122088c6f702210d5e351953085bb02d49cb82b5263e4f8416e43338752567c9a242f9850e5442113c6852d31))) (q (ReplayFast.packedGroup 6 0x3de47c1806b1e7a12547af8f970bce0cbc43988b3020e36a424b83d930623e2c7cc86830eba02e433b410780aa028402a80b51f2e3e0c0358f3d092a3d7c19788750fe24cf477d80b92c1a05b40988ee0817302d47cb82ab0572285a035c05503ea01540258f7901723e6403597ff1f2102e602a80b91b52028405a81071f2d030e3f788b30d120ad4a7640b980aa02d47cb8689056a012c7bc80c51df602e47af849d1f1656e498f40b980aa02d47cb8689056a500cadc80a1892e3e2a041c0b51f2e1a243bd82b500963de47c1859b092a3d7c0418f9109065ff47c5875d22be18542c184671df603146d44083892a3d7c035c0b52e323e5a02ac04b00fa015402cc04f0955015605a80551f0a278c02c86830d4e1a8c34f8f371f0e3e0413e8da3018a3bd40358f7f093a5c647ac406b883a1d7498f85830fde20f4459887705ee182c306405980aa02d47c289e300b23cdc0358f81002a125c17c8f7f1e46020c6d180390046527c3f787eb116651d40598f8714b64a347ac821509b1020e03e80b500b201547c289e31e6e01ac7c082f905ae031441497ff053a3e1c21f84f11e9101ae05a8f8504fa368c24280c52ff63bd47bf931f0fd6212c197806a80b3015405a8f8513c632a4149805900da368c11b8115302101b605a8f8500da3e1c52d808280db11cc05a8f850d0a01b423b8083886e3d62036c77b016a3e14bfd86150eba3dfa02cc29300aa20a47c04055816a012c03e859b00da016402a8485018a020c05c80a1092a0654bfd8f310b2e0b5c79c931f0fd6212c1978015116e54c421f876f1c8e160c5a040a180b2020c02a806d016a01f4341869f01ba3cec78c816904c5020e02a80c500b201b404180a10d061a8c34f971901863e5206ec48507e60eea061c2b5016a01f400a8ef90372107479389f304ee22bc7a640a1810601b415a8055018a121402c859b016a01f40ca97fb05ae500c3f487ef100e20b441e88b301422d7406e80c302e6005432f865d04e6512cbac878f16dd05ce2f3860d0975037622687492a620c9400a967712d1030ea0187eb10961fbc41e8eff1e5a0cbcbb68015116e3962050c02f0d121a1c00a865f116e54c41398e591dfe3cb47ca982d27e608fc77281af02f62a9a041c06d01061a2434384951ec600541ab408380da0ad402a80c5090a016405a807d010612540ca97fb020a3bbc16b8f1d02d64c7c50e87ef030220f409d976d1e85020e35184cf092e1a7c3518055018a121402c806d016a01f424a8eef01863d6cc1f83bb0fde26ac78e405580b201b402a8d9901061a8c34f8dad0142088206dc5cf115d02866d385e7065e21cc45984970c1a3692041c05900aa366403680b500fa12540ca8d9d1b2e020c1ab80150d0e05a2041c05500fa02d402c81951b2e0b5c24a8d9d00da366415a8dad0d1205a46d38497064a3694a2584f680b301b402a807d0d4e0a4cc1884951052553c62d8d9d00b2369c6d685e708ca17746cb406d80aa02d46d59845016a01546d580c51dfa32dc03e8f3f00da1d2452d86a303ba0d5c7b086611e56005415d829d1ea101b605a80551b56031477e859b00fa3e6c0418325092e3e34036858302d6036cbbe86d90f260a9c2ad4083816a3e6c02a8dab018a166c3a8843f092e01b677e8f3f083a01f47c6858302d60744205942904262d0202ac59b016a01f402a806d1e7e020c24184970d3e12542e983250ca2512c17c8f611f360b5c109846716a62d343c58b5680db0a4caa780b500aa3e6c03e805b196e1a9c24a80591e563d842cd972f1ea20a4c01180390cc21d0c24b8f8d28960d5477e814102623b241d88ee32c4a02441ca88092d4e1f4442582572dbe2c042af8b0680b30a4c0dd865f0e1a06fc10c874300da0162041c0b500aa3e4c23980230452020c14383352861020e05a8f930452084c2c84055816a01f40508015015a0154192835701061a9c45781728107005445b8665052605ca02ac07d016a028400a80ad0072166c3a4875101ba165c16b81730906125c34f84951052512c13980830fde1fac41e884b00aa3d8c23382ff2fda2d4a02ac1f10d122dbc02a8b5c83e33ce4798875d08ce2d5a0c4c68914e905ce01c8f3b1e4e3e547a68689083209dc4c140dd8142005435393da815b0a1ca189655037660844f240a180b6166c05a807d0bf202b424b828728625954a779527080a02842018a8305b6227c1af8361069a077442b84950bae1c840ca84ad0caa5b6c2ad80710986132ca2b801d03e213ec28c83a90a9e5e6c1a08151031203840c581730bce11b46108a3b0efa037460f41739eb63aec0b98ed4832b0a1ca189655080a0b6c541834d10ae06ec49c8825026a01b403840a1816a125cb2a952703760a1c2fc807d0d4e608431c870d037e125444b89390e8601b418580598b9e0a1ca7781bb0142515cb31801b09460162056c5f900b602b42228f19018e125424b8f1d1e5a1a1416540ad892e065413e82b900723ce405682270989065624b82b9052602b4aa78495007204141138f6280a7014c24b80531e12497492b814b093a427c9238195233a0824af98e1f08ce56dc10d4209832a467405a8f0924ae12749238043029e392c0a5909f24be48b4a0087e90fd6201c4168139225a024406084db071e4894146826f035e009c3e841959e12) (q (ReplayFast.packedGroup 6 0x12740d794e125a5055e21f824b0e9219843318a270a620efc1b98a20824309ec20b8a0b04962bca07cd55528721e5a060c14f1c9604e40a58145013202d402591ff211247d48e28411004a0cac15a827b01221c248fc849d23ca010ca01876b0fd246c43ef828d137e117c261941314e102660a280c1027210440a78e4b2be6382401c804b23ea0a640a59089016a47fc0e1807d0676127423586a10ed6197c33091b10b96026431b40c18532052caf980b5018239bc875954f0042039c9cd80b5029e04e472591750656106c0cc40c18532052caf980b5038601f404e954f0182376c876814f0272392c83f835502c2439439c849d2162436c12190e70d4211c438689390133006404c40c1abe603e40a781391c9604841e982b90d6650144188df3132a202c0604121829e048207cc7e9105a1f7caf9814f1c961acc09c80f9024304e41ce409982960b7c04c81452be61d343a185570ab2048436e836306a2042c2974121857a130427584a881f338bc1fc913e80ab015494f938700a6053c0a581391c96127c8744055a70e012c9be80b5272e014c0e1805504e609fc14492e71c960ad407c803723fa105c16e87ef107a0bbca6282150d06516c17e939909120e2c3ba40f980aa09fc9738289016a4e5c0298e6d293e17ac3f5837528ea12749fb935680ab4e1cbc39387029643a403d802b00aa05148fe40559cda0244adb860504c25d32029c05300aa03e47b6812123fa055c16e884525cd055e02a805301f24e1c7b68157050a052c8748033027245cc04881bb024247f405a807d0fd21fac3ef880728ea212cb12938f093a4d5c021847b1cda21140ac847882af014c02a80f9024247f47b69387029e392c05a9397253e0ae40a5813921d245cc1ca816102ae0302090c05500a65eac07cc0b5009601f4a0e8f6719363dbc64f8f6502d20a1c0c4817b024207cc331801501f23ccc16c827d1b3d03e6a0e804b1eca3d9c0bd807d016a326c64f81691ede062409081f302823af42cf81311dae0244b2a9429080a0a1c412838f055606fc18280f9035a0574b99412183760a1c098812082f705a4a0e8f67016a3dbc0258f650312392ca14828700fa3bc40bd889f0b9e197c0f0967d0fae085c1828d9f1ee23dacbd884730836116c4b6417ba83a3bc47b380b51ede012c7b28169031250a41558c9f193601f40f88f7103e605ec2c48f69039e072a0f9c2870e9a1d0c72886dd28ae0fec22484a882f759540bd855b0752234a0f8d6550e921674c3187bb02f5073e03c86832b71072ea0e8f6902d605a4c029428831306ec64f8c9b0ea259940a683a301b63b5c75e945702f6051cad3857d0b3a3bc47b481cf1ee105a6a0e8f67016a01f478f81cb1e660b5c0c48e4b053a051c0f88169002a605a0f8cef1016a3dbc15c8f6700fa3da40b58901027606020c4c07d016a072c16b941d1e3e3dbc15c8f6703123da4078814102623af4aff8ed681e33da41d98f3300fa03c47784189a83a3c7c0e58f3304ee0ecc0258f651ece02d47b78c9b0eb205a47b580150ae63dc40f88d9f007206220f8c489047e5a149ef91dd2b36561a0b4c0b51ede1a1c0b485fe8397507478f96d71ed650747b3829300963d94aa78f71016a3dbc15c868502d23d542738d9f280a56e41bb41b9a706061624e93508173058403e80b505ae0e5408c880b0fda02e40e592e8817301f422e405580a60154a0e80b882f7515c2ad40b3816648520b9c04b241639ec99890f723025a5c97a411580d2019205cc0b900aa211408a849525b50486368971e822b01540908e5529260452090d69300a9045605c8121022a02e40b9849522d105ce09c8054822b02e408a8121892a4da208ac0b5104602e402a8845028a01f405a82d7022a47bc2a391bb093a048490c4115822e01f423a40b980aa2114025807d0172524cb498e55022a051409c817325e64aa4904917f055a12642834173822a052c09c967304e602d424b84850b3612cc3418173261e4a248aa90c92faa4c120b9c173082e19f490c4173808627cc4c182b5257d0456b39804b00fa4e8497e92b1016a125c06282ad05ae4ec4908816b082e240421389428173113402a8845017217e405a811527723a0497e84e50349045605c85f900aa21140a28173048204520b9c0b502e64c3c8e7802327ea56f40a581cc82e711b40118229030a07cc90f816b092e4efa08ac313032502e602a884501723a04722814b1bca125c0c994030fd2201c7408e892c4a041e09c8dfc8173125c0218055108a02e49d880b5028a091490c87eb08ce51d4ab4814b220902e608a80b9016a1a0c354846702f6041c241817282f7015442293b925fa1e8c9dd417380aa21140a2814f1006473c90f854724420ad4b1c89f2822b015442293b5028a02d490e93c100460fc40a5823a81730154422804b016a02e49dc93a125fa527c24182b500d6169c9dd86892b7102e602a8845028a041c2cd80b8820f01540a2804b24120fc40a590f4817302d424180b900d71fac425804308ce1154b6f85e509ba01aa05cd33d27c2473c15a921e80d7008c3f487eb10c651d4ab5806301c2081a02ac04b00aa3de47c1859b00d63cf424a8f5f01723e4424186b10d5a5f4c77d97fb1b523e2c0118467267a0fc4bcb87eb1d8e038442584e32d6102e602a80b50096) (ReplayFast.packedGroup 6 0x3d5400c813b029a3b5c49b8ebc8033019c7b380b51ede0064799804b1eca01fc030849d0fde20f403e8ef10b120ad4725827b082e1404a62818d0226367c3448687042a3dc41178f6a80ff012c7b28f6700ce1d6400c80b51ede070c16c8141028e367c75e8e4b068a10f2033c0b51ede006479982b500963d947b38f6900ce0b640a08d9f1d7a00e44234067816a3dbc7b4801900ce12343f6888d0fd2201c76b804b1eca3d9c77886e70e663dc4c318ebc80cf3da405a8f6f00323ccc15a807d00963d947b380671de260fc3f487ef105a20f41cf8f1f027612a4725827b082e1404078818d0226367c132840b042a11fc4cb406782623d9a00ccf6700ce3bc403f801908fa3da200ccf6700ce3bc4098804b1eca01fc0ae8f6700ce3bc40a08ebd028e392c195809b0eb2009464f8c9b1dae02443b58f1f010e00640d781c10f9a0af436e87f30e8618b44df4087850206fc2cf821904d60afcb25407f81263dc47b3804b1eca019c778859f193e02d47b78c9b038601fc3ac814702820d147258ebd004a0cac04d829b1e3e0a0424e81bf017204c476b8087035e071410c826b04de26b4ae98a870d420aac56d8a810f020c0a043c0b51ede02443e887eb1012021c08c838f060102e65058af702ea05e42bc836515fa10cc3c78af28137010c2ff409380ce3bc405a8f6f1ece18e431385c71e3e05042e08e4b11fa3af203fcf691ece019c7788f7101263c7c098807e81273d9c0338ef106de1a0c05a8f6f0646105203fcf691dae02d47b78f710eba3d9c0258f6500ce3bc42cf8281058e024c0a38e4b02823af40128091065651b414a807f100e1fcc01c8043033a22240588d9f1eaa15bc261847f2cb1024e14081411d7a051c0e18e4b065612045144067816a3dbc03e818b01263d5404d8ed702c202e47b880bd00ce3c7c0df80c11ed20604163877f0eba3dac2fa85e7149903060338f1f017a026c0c58f6700963d9464f8c9b0eb203040a884d32eea1b24ad340c19ece019c78f80bd01363b5c0b080931eaa010c0a68ebd004a024403f406781363b5c0b080931eaa010c05a8f6f1ece070c0d882b9280e583403387e91c9605344de8ebc817b026c76b816101263d5402180b51ede09cc14092d11e3d02e604d8ed702c2024c7aa8043016a3dbc7b386392a9e3c7c13992d081373d9c09d80931eaa010c05a8f6f1c960e347258f6701263d540258f65193e02d47b78c9b00fa0a0431c81bf1ee212a420d8759079a026c2fa80b90cc655c4a9e40b99936327c1e6809b1ed6179c2c487590c723dc41408e4b038602e438681351d7a0d142da832b060a2e1a05cc5e70d0a1d0ca21844f17ca30e425a84b1189e1e1c366409b8d42067a049c18b1ece02d40498e4b013612747b4816b01723c7c1408639058e3dc420d81351ed202d47b78f710eba392c0e1807d1d7a0cac2408b8d117a28a205cc0b50e723dba04dc0931c963b5c24e80b51ede3d9c7b4809b1ee218e4aa78f1f017a102204dcf69016a3dbc0258f6506aa03f46cf87651d79024e7b385c71ee2015476b80930133053475e4093816a3dbc07e837680ab04ec7b3404180a6015404c809b23ee01043f4880701264d4405c8149026e12741b340b98132024c9a880410fda523c3f594750fd220b404d91f7017257cc7338039053202d49c4804b26ee392c359929b0926438c07381db042a089424e938527061a843bf816b251e4e2c0c8857d062214da049c0410fd6212ca3a87e910c620b440d88070132026c8fb80b92be6399c0108299016a4e246ae8d61038601f412193850d42138423382ff2dbe038407380ed01ca580410085e921c604cc0a4916d1c960584164929b0e1a565431b85c1035e112c261811d2c7a0e4c1cc832927ca5c741f187d303b205fc22083b71469010604c809b23ee02e4af98e67004200e414c80b52712358c6ae8d611abe012c9bb95b51192501499e916d02ba0aac15c938302664a6c8718137066654fc073849d1c9606bc9a895bd014a4e14049981b0b82517c02084670892218c0f340b98132026c8fb80b527124b8405c983f280606e205cc09925c202e4733802b016a4e2415a809b23ee012c9bb87e90fde201c4168851107a0e7c94d828d0182392c0a4813721c60d9c01280df030903066b18d5f038609ec20b818d298a087c3418689270a19849c5917b0e6e0f44194848f0202133452a40b9816a02649c482b5013647dc10e81eb293e039c3f790e3107a05240c68e4a813702d404c938900964ddc04d929b01724b8416c839f0922399a05cc09901364a6caf98143027a399c72590e3025a00e4095409b8136050c096839c81370a3405a80992712012c9bb81c300fa4b8416c82b51cce594c10e81431c9603e4247827b15ba13bc52940998182053c72581390296051404c80b50242055c05c917522961ce43a2809a8173055c05a816101721ce404890ea82af01f405a82d7254214549408475227d0486060814f1c96052c0a28099016a01f4146812121d642fc15a827b082e044a090c1c3029e052c07c828d0182392c09c8145013202d403e832b02ae45d48a5827b082e048422f809b813612748b14157829e392c19580250386052c07c828d018204e40a2809900fa058409081691416055c5118a71078a1d245134169816a01f41a181810bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ffc7cc406d80ae02d47cb805300cf119c374405980ae02d47cb8f9100b23cf434380610c1e3d7a030c4950031016602b801903ea015c7c880b51f2e3e0c0258f790032014c0e18059048636a202ccf910b36125c24280c507b23e2c77d8443234a3e6423285831815015e00c80570d4e016405a80611f0a019c06286b1061a368c7c08f23057201b2033c059016a01847c2801900ae1a9c0298ef5092e12547bf8f5902d6010c0338da3090a0f642598f87013603ec32f86611f0259dc088409b85020a5c791829b1e91019e0308ef50032015c02c84971efe05ac35384951eb202d47c280530486019c7c084832ffe3e1c0d180858eba119c4c8406784e60a04ac28f2280c3016405a801900ae1a9c029983100c204d40338dab1d9200840988efd016a1a9c24b85171f19019e0308131003201642cd83e90032125c00c805900c204d402b86a7092a60c402980671dde3d6c6ce8f5d035200840d3406780320164030813b026a015c3539831016a014c0338d9b1b4e363c6d289791b2e0c5c1408639058e5c446d6406784863be47c483f11d89018602b801900b21a9cc1880b500a60184230848300ce021424b81410179019e029805700321a9c02c806109065cbc23084953062019c24b81410172026c6d38edf13863e2205ccf5b1b3a3b542fe81a881375a1c121886d1b22363c6d288072c4902166d58ee31f26217477e406780b20064030848308c2015c3539831092a166c0298085092e019a042cd931dde090c77c4067ac1e02d40e1807d017602043f487eb105a212c03380850c72553c21582732d0e5614793408583860cfc05d80810fd651d403e8181013607fca068f9480c3006402b80590d4e04bcb9788d30032015c35380590b365cbc03e812f3062125c0c08495016a014c2ad941328960184042809b01723bdc77c8eef00d614e205cc4950b3602ec46480b903fe3e24035810481733e540358f62813701f40c08d931b4a36b405d81fe810b02146c98d9d0176179c22b408584863bbc7ad8f4306aa3d8a030cdab1f1a3bf47a883551f350166025807d00b1015e025807d00b2018402b8147010a006403080c5016a014c7c28da30dd212542338f5880af021400c8061018a02d402981c301363e143d08da30c2e00e410e81eb0dd2527c7c0969d01c211843f584970d3e1254344884b1eb2015c7c3409b810a006403080c5016a014c0a0809b0172125c24a80bd056a1e7437480c104f6119c7a140c18032031424a960f28021fbc41e8053043a0ad434f969d05de1a2420980c10e9254ba060c01900a6070c26a40bd9b563b2477185fd1f1902e604d80610282006406280b5017236ac7648ee30bfa0aca05cc0850032014c0e182b50172527c3f5884b017a3d3424a84c8817b021415a80b900320184029809b028209ec30b8ec51dbe125c2fe8f888173006403080c50136050424b879c813704c403040858032018406280411e72366479b81411d6e17f40988ed280ff120452940618032125c04280610032014c0e1807f1dea3bac776859b01363bfc3a48a5b0d4654c4a098eef09a608b43308eb12aaa3ba419580b90d0e0fa477c40b980a609ec15a8b2f04ca1a344f9409b80a609ec15a801908321a244f9825280ff021403080b5003201fc79b8f390b3605ac04d843f0ede391c2c1875d146258745ef409b80a6006479b802902d601840fe877b0e921a8ca989413098a170426184d30cc23adc139832b281e1fa43ef881b0b9101fe0428061016a0064029807d00fe3d2461a859b307e1fa43f5882d28ea0e7c78d80871cb21d2452d86a328265bcc7a184d32e324fdc7a68d9b045e1c6c0a88235023612fa043c0c3307d01fe04282b50032014c13d841700fe021c7c7868913e60412043c07f1efe021400c805314b61a8ca9894131eb6170426184d32806091c761407f882e014c13d8085056a018405a8019038605acc1f807f2d461fbc34186890d0e20f40c68501042a021c7c38f811b46169c52d97cd045e13b438d84830b9610c49e5820b04d5021e00c859b07d2021a049ca0f08162b7a043c019010a105c029827b056a05acb51983f0fd2206c3ef86870d123e541ab9863282617043d48ec4810b006424a80b500323e1479f8efd00c23d4420b805304f6166c0e18f610086125c7c6816b2aee1fa43f587ed103651d4a4793f71b5601fc04282ab010e3e4c1f985c507ea3b22043c0b51f1a3e142cd8f511dfa01f434f837f1f361d24c31871b097e0542042c0b51e7e3d4413d8efd082e3e340b58f61008655dc3f6948f0fde20f403e82ef042a087c7c98085045e10fc7cd81d10b06102c5a04085816a3e142b5837f1f3501fe03e82d70546084c50494c915bd018605a801900c23e140a6813b1d923b8c04884951ec21474159406180320184775825300323bd409d8411029a3ac404882b5092e5a9c77b40618032018479b814d02763adc769807f1e6203fc04880fd2d4e391c206859680ff1134262849d01fa3ce2030c019092a0ad400c805300c23d64a0187e9105a0e7c791840d1f0e1a24adc831c80c30ad400c8053029a04ec02080bb010a1fa43f58807105a212c1cf8061081a21e4341869f00ce56e477287331d95019e7ad832f1f1101867928ed10e663ad2020c4970033014c0208f671eda019c03f8ef1093a) (ReplayFast.packedGroup 6 0x15c03e88a7053222fcae18497092a004473e8e5f02d6010c04087e90fd6201c4258733065e37dc73f97ff09fe01ce19683150cc101b60c58059016a011402b801900fa57cc2798513109e0b5c3b7843f128610a410792fe80b300e402280570032014c025807d1ce657cc27980b525da4a949d1839f00ca20cc3f7983f092e4e7201cc0b500b2014c025806d010600e403990ef01ce02bc0f592ec80e700e402c8083267a1fbc41e806d00ae014c0258149072e4ca415a850080730164041933d0fd651d402980210072006404d807308c2120c99f940d21f901ce04d807300b2020c036804500ae006404280af092a0282057c0530042011400c86a70a2d02861f892d6813701cc02c8083267a1fb444687e9100e05ac2ae806d0072011402b801900a601f4453814903fa0a6c942828d0266453cb9286e7071e391c136894d0b4e296c35196ff05ce1c6c04d40858aba430c14c86a7301212540d19103010a4372039c05901064cf43f7883d0fd220b4036804500ae006402982b503d61ba4043839f0a02039c050814900e5028672c846714b64c5a041c06d00b2015c00c805301060ad40f5949f01ce1fbc41e8501092e143487d40838032125c03680a1010601640c5804500ae006403e92f9114e0a6435395c30966602487d8011065a19842be80e70dee1be41b8918302ba0c541d081288143020c00c8053090611dc24b93af04864d9204dd2fb04864b5a041c04b00824e72039d0b3081a440a036c05900a6008400c806d25fe087424b849527664dac233965e80db01640298021008a015c00c88a70d4e125c88085172765016602d804500ae006402981c3009601f402c806b00ce02d49d183472566575c16b92ff055a09341dc406b816a484a033c2c306d61a9c207405980b6011402b801900a6070c03e866700ca0164033806b068e103a035c28d0cce070c8e488a70d4e60849fe849709fe423438684952e36225c2ed826f241a483c8f4942507be0ebc2f391db0a06512419585a7173a28942b18ba680cf016403e80650cce00e402d804500ae006403091c9236a0a6435382b9092e570c906801100ce475cbff865f0cc215f490a8315047a1042033c05b00fa019402c80610032015c8e480450532199c18391c080c3199c02280570032014c03e85a9027a0d1c0a190c307d24a140fe897925f5016603e806500b6011400c80530dd2527c3f4882d073e01648da85a9092a0fa4716405980a61ba416f807d0cce011400c80570386103c2338424808b015c00c8053008a02d403092fd27720ad402c8e8103d6527c3f787eb107a212c0339211092a01ac0d2406781ce1404a8a90fe80b3011403092fd00b202d49dc82b500ae00640299673092e031413993b12422021c0b5983f277656143f78513256220f434194c50a1501860308019008a015c03392db092e04e40a5930522aa0b3c864406780ce015c0368145016a015c00c8073092e04e40a593bf23260b3c884407380ae006415a8073092e04e40a5921908225b648494073856a016400c859b00ae014ca0187ef107a026c039805702963792039d4030fde20f415a80590032166c02b805300e6020c04dc485029e12cc72a86832989020e228801880e7500c3f4880700ae021c399813900b200648ca97192ffe463a036c0b500ae00649b982b5092e04e40a5936f22d257fc86f406780ae02d4022805300ce4b6c9b9821d04fa0ad40f5949f26e21fbc41e806b23de039c0c6951521bd01ae02c80570032014c0a197df0d0617aa033c0530042015c022806708ce0104982814b21924cfc54640678032014c24b806700a608740108057016a4efc233950302da04e48c9405980a6070c025807d00b1011602981c3009601f40228059a74202d404e93aa808b006424b80b50032015c4538045018a12543588059277243fc9d88e81034a21b4403812d2c4a461a02cc057028a011605a801900ae229c029804527624efc90c91050b36053c24a91d71caa4dbc9de8979065e119495a88752cba1f94c298e88808b02d400c8057114e014c0229211277243fc0b5802500b23a0499f933d08c21fa43f69809100e523c9dd873306a6461c09b8e5480b3006402b8053092a59740f2936925623954021829a808b006402b88a70b3612548eb804508c2121402c806b0326384c6f28e8b065e05ac43688072a02041a035c01900ae229c24a804508c2121402c859b23ae053c72a80b505be014c0e1802100d6487c27a92bd243a0cbc4bc82b710da46ec342886304fe488422584c302721d04b21406b80a6008499f965f039a441a02cc05323de437c7318029267d011600c84950b3602d4c04804523de4dcc0579374808b015c00c859b09661a0cc0480530386475c221814f016a229c0228059048201ac2e28c0b0b06487c15b8e1280d73a2c90e83f1220d016600c859b00ae12cc341980900a6070c8eb8443029e395424a80b52ce600acb2e830900e601dc026810907c217d430c93c106464ae2022ce5503864f149e1910b056e11942e2832b008a3a3a02bc0190096015c7bc8f830b360164241806d0d621ab424a97d31df65ff47af8da92c1e3e2c035957680db015c00c81f500ae02d47cb8f3d00963de400c806d1b52031477d805901061aa47cc80870141020e02b8f3d00963de400c80590106)) (q (ReplayFast.packedGroup 6 0x6411984972ce604e40a5814f2d4a12cc0c0876f0b3615545198bd502ca3f1c2638f9c80fb60d40324061801a010c34184b300321a0c11986890cce166c2d0906120ea3fa4027802b2ce612549f6884f2d4a411c16b90150ede118c2a8400d8086126c006801900fa0184811407d8d061a1472385a10965018600c868300c240942ab865d0ba63fb474d802b27da213c09c900303fa0cdc4da40618d0612ca006c49700c2006403e8e4701061d6c042901d0b42021c811809303160032049c01920423f047ea81810b0205942378a38810f00647e09021185a1aa47ea81810b02059452240858032408416c806103020214bff9022810b00642d090250032296c351901908ca5c32041c06100fa391c041818b018a0032041c0191f8216848108fd503020594041901d0b0228e452286a908de408a041c019204205943338083149e1a8c8124083803240840b285a101063e9401387331012201c3fb88890ade137424a9019010a15242a784c301c255e2042c0190e361eac81184651479020e2d084d32c824d24ac5407d80324084333877b0eba01f480e82d90b363f542c1806103023f040b280fd14963e94269832680fb125400c902109fa1d743bd8667203201f40308fc1001a006481084df09fa05942318a370ec6290203ec0192042406426f84fd0eba1dec333961d2b42118c6044061803204e474d404380320114021806080d70064030d01f09364b82029c6a7090a05c49998237005e0a4c00b813f06da5542021c0190086011c7518019008e57cc833404b8d5a5f4a022c0430096014c0308053008a01ac9c2929b109a495c8ae8f6680d7126c029404580a613cc02240538032419c00c906500d6402c4268ff700a60a7c75140538032014a035c0190105012e00c804300d6012c82590670d3e01f4041c4f31d4501f600c82df0cce402c16b97608097010c035804b09364e1c00c86670076122402497bb24ae01f410a80832aba4a6a041c4f31ecd01f6a548f6680d7006434386890d060b7c333805900d6412c833906b20ca121c27984950a26402c16b904120ae0abc231894480d7006401582df00c259cc427941d093600ec01b93851c964c9c24491f70406105c34b848f12b5018624d938680b3011402bc0191d45012e00c82730086012c029d6731d45012e1399673008b126c7b340438032399c24d8dc280830e5412f40398b36475a00cc041031600e402280570032014c0e1804b00fa053c05a80430afa166c2d0858b013a4cc49d293ad02d60d5473d95f302720f5c2844043816a01040c58039008a006402b8053038601f402183e900d6016404080530386006402b8045007202d4021806d029e01040c5843f00c101b61f487490d46125cbe2865d28265c6c29d878880c3010c02b8039027201140a780410316006403e806d0ede5b84030406d8e921a8cbe283312825018600c804500860fa402981c300fa02d402b803900d60b5c4a1890500a6070c02b8019008a00e402183e900d602d40bb8059049a04e402081611236087c1128dee80b3014c0e180570032011401c804307d201ac05a814f0082062c03e96732be6121416b84b30d46195c3b7843f00d9010e02b8039027202d4022814f0082006402981c3009601f404e9331008657cc279849511221424955936305764ea2021c053016a011402b8039029e012c03e81c3013a4cc40a590f7065601040c58019021a39ec0b987e705321a9c28188e6808300e402b814500c2010c12a8039003201f402981c300b202742cd86670082011402b814f02960fa404091cd03fa25e484240818b360fa40a5814f05321a9caa791c10cbe21ec3a68559096251842ef854d0dae4f44b24406180b2010c029801900820e7c41987ef293e12543a28e06808700e400c807d00a6070c02c809d0b36015c0208045029e052c24a83e900d60184700804323720adc13e8685235a032c8df406180ae051401c4059808200e4022801900ae014c0e1805900c202d42cd814b07d201ac71a81392172125c8a485fd256d01ae0a7828d27de176c1378139080e543a030c0b500b2011402b801900a6070c025807d2416019c95540598072015c05a804100a6053c0a58139028a38548f09095038e1042020c039008a015c00c80530386012c03e81972be613cc0a2884f02960b5c020920b23c246f48e89095090a0ab41958804808300e400c8057028a1254b39827302960114427813909e657cc02981c300fa02742cd8497090a22442598683008601048d6860f2371010e04a90868083506c41987ef057215a4169960c8073011402b801900a6016402080392ce657cc2798497018a125413991c9236a483403591e92836178c416920f11565ffc05940398082016405a8039008a015c00c8053038601f47418e0d00ce575c24a80611c6239fc2f18e5e8083062c05a804500ae0064029807d00821a9c351869f008659cc279884f2d4a195c16b876f00db25d44a185c502ed010e022801900821a8c35380b500723a0c71f8e85010e125c73e40418316016405a8039008a015c00c805300fa01b474180431c7e0ad40208e7d02d660fc04387e90fde3a14416883d14b60e7c718828d081a1c7cb798e4f04f6105c0c68093042a5824a6487b50906172cc208a08808700e402c80b500da3a0c0c580450032) (q (ReplayFast.packedGroup 6 0x5d600c900e82e700647e941718032401a0b6c0191f4505ae00c902082d300647f04161803240320aec0192099056e00c8dc482b300648314157803241b20a9c019203104fe00c8fd8825f0064839412b803236ba090c0192029047e00c8db6823b0064838411b8032371a08cc0191fc5044e00c8ff28223006474b410f80323ffa083c0191ff9041600c8fd082070064800410180323fc207fc0191fed03ee00c905c81e3006483a40ed80324042072c01920dd037e00c8dc081b700647fc40d98032412a065c0191979030e00c903c817700646df409f803231fa046c01920a101be00c901a807b025405a802d807a3d9c04f8e4b007a02540238037009201bc01680a302a2032cac984a51ed212847aa808d1e120cac05d812701d21604263846309be088c00140bb8186027c725803d012a01240378047006e00b405181512b260234784827b094a504c7b8807901ae02ecb69883f2c3a0f7205dc03d012a01bcac984a51ed23dbc04f8e4b0186032c20b8047006e1224a098f71087e1d7403c80ab0cae02ea065c03d012a011c01b8ef0805b00f404a8047006e3bc401e802d013307a475e408d805e06ec4ab9654805b00f4061809f1c9601bc0688099012a011c01b811702a2023401688111ed2059432983530ffa049a046c09504f63c2464f86c4805b1ffc9ea80950092027c01e8047006e045c0a8802d0186034404c806f1c96327c7b486c502ca5634ac78f09011a002c00d80d9024e032c40f948f06a61ff2065c101007a025402493eb019650cc7b540d9812a5d542508f5481a3129404a406f807a01bc78f40cb835e5694b1e409f818601bc01e8f1f013e08ac75e409f812a564c64f8047006e326c02d80a3013e3c2404980af812a564c1458f6f008e00dc77884a5027621e43d98f691dae1a0c2e0873301fa20347b887d50ad63dac10f84a11ed63d54b0197a4813f0a2c3918049005e06ec05782830a32006c13480db115e027c1cd40c3807a030604a80471e6502ee5f18bd1088e2f5a055c2c7162101be01e8095008e01bc7994099ab260252037c0ab012a564c04c9413013200f40378f09012a564c02380371de2026c7b880bb1dae030404a8047006e3bc402496851176129475e80e1295e3da205dc03d1ede3dc43448095008e00dc778809b055e02ac09d8e4b094a3da41e5889c8133025401e80ab008e00dc7788f6f2b26049c05d8f6b01323dc4060c0d7017b129403c40998d0e0abc2c68f69017a3b5cba081651c964a2c04c40bd8b1a3da42c0846f026a04ec75e8e4b004e03a4263810304ee105c179844b107221fc29582f08177025401e806f1e12564c05585d30ca202540238127007a01bc7848f6f055e00dc77880ab04aa026c05e80bb026a04ec75e843f01d2131c4f38b3f30865d9408782d4817b0254ac985d304e609dcc0b8e4a817700f476b8095008e00dc7788f710d12026c15780bb1d7a0fdcb9a87fa817700f476b8f710d12025402380371de20534bb58e4a80df02ac04a803d2b263dbc1578047006e3bc413a839f282a20dc05e812701763da42c6806e817700f413a81b1073e20bc40e93eb1ed620c440587f7012a564c02380371de202ec7b887490d3a030476b97410e66026472540c1812a00f4ac98047006e3bc409a813b1d7a392c32e85c103d902f601e8f6f012a564c05584a528263da47b880bb8d121da2055c03d1ecd01be04d80d11ee100f602d80b9012602cc05c803d24be0254ac984f3244a011c9168037233a213c7258139094a44b4ba09258807b0254ac9884f1c9613cc023803d250202ec0a58139217e0c3c8a5403d8172016c04980952b26213c7258047006e02e401e91ff082e13cc950967304e6052c09c84a521d645d49c8832b072a16fcbbc403d812a564cb398273109e392c05c8047006e00f40d8839f105e1fdc40e93eb0176052c09c84a500de422483f974121c901be01480952b2659cc139884f1c9600ac02480470656074c10a806f2952038400180ab098e0244093848922e102ee05c805b012500f604a959309e602e402d803d216202ec09c8092807b0254ac98047006e052c01e40bb812a564c279913f008e00dc42780a302aa129494e80952b2613cc0238037236202e439980fd10124a8c3fb941307ee049a05cc095016b0174ac940b3a2ba0252057c15b02a50276101842e81373ccc20e8f70812b006474f8019209602cc00c904b2e96006404d80371fb60274824904b012a02bc804801900564fb482840af8032406c7f9827b082e0e540a58fab01d20094195809110a60f2204ac0192096052c00c809b203600dc7ed904b029e392c20b80af012a414c0ac851514b20b5c828829f0ba62b7c06c843e812b006404a40af8032026c04e904b209200dc7ed811f012a414a04ec01920a2006474f8019005602749f69008813b006402e809b04aa0b5c80d80371fb60274725904b02963eac01380af016704e47e240af8032017482982af04ee105c26d83950a4a5d04bdf80911062097c195904d0fe6202c39b8ff30b12569c08c829f0986063c57240a180323a7a04ec0192096053c74f409b80323a7c00c95f320a1025602e90508127010c9c440879b0e112a042d0e921b6017406790ea8107006424b805b00c20034333807d01063ab4027841d0eba160c2cd81aa8107) (ReplayFast.packedGroup 6 0x28202ac2792d81014600d82c90e220c7a024c01b213e144403d403d83160552015d175055e44fa00dc0031c96006c04a802b109e564a015c02b00060154725402b80a200ac024801b012a011c01e80031c96024c26980751ede3ccc7848ed71d7a3da405787331e3e2034419839e80eb034400d4051803602540238f3300563dbc024803d0986000c72595931ece06240a688af1e3e3af42e085d3002a009c05484a108963d5425788688093000c725802b0076053c00d8095008e00ac093803b0092000c7258ebd00ea3d54028888b02763b5cbaa817c80eb006c250809480a3000c72587f701ed012600d80031c960254ac9805d029a00ea015c0b90037399c0018e4b029e367a001c01b005638ec00180971c3d00ae001801b1c3e02ec16f9315283a367a00dc003012a0234ac98051013a105c059802f012a00f4261804907660174052801b0056118475e8f6f004e02d478f82af0152174c11f807501c202fc17981f913be20e40de82f50d06193c2508210815302a404a40b5812a3d4c054c4a12c0500ae054801b814a02cc01780952e6e012402383b3031600ac0dd96552852327c00d840501c60542054c05d013a105c05980950092011c1d9818b1ede02a4b2a8f5328520a1c25084051ed65ec47aa878d0bce2c2a054c0b31e3e0294059803d09863af4013805d1ede0274017809500920ecc2528f6909423d5405493f3035e006c25e80b51ed61a1c49d40b5805e174c11f81f9017e1c0445d84d6815301747b782af105e20b443288ab0896231c7b585c10ca210b47b840a58166327c051805d013a02cc04a86c5094a3c7c7b78f692e82026204ec0b30181014604a8047076648b402892251e1204e48969673054a0174044d25f2e8201ee252925880a33c2404a84f32b2500ae79982771e3d000e04480031cce02e401d40038112062c04e8095007a011c001814b027200ac2ac807b040612941d981c3007a077c04a818b085e012402883ed080a0f9a028c3ab01aa099c00d40038006025425080952b26129402e804700a2028c7aa8f690bf60262001c095008e3ccc0e18095008e0ecc05282a9094a0174028803d09863af419580e900061fdc40a86931ed102961d981c3007a077c04a8047014a0ecc0c58ebd1e663d9419580a9082e24d4579409d813a04e46cf409d9be6022473280bb094a39a404e8e5b269e08c204ec4a10175022604e808909a600f46cf809d0296022604e81c30766062c05a80bb0112030c71d8417019a04e4a1c833d068a0de40ef8df3069e0d2c36095a7262a532c0c18e6901f205944ca8a2a819b02d40618e3b082e09ec0448ddb065602ec04e83b3031604e46f980cd00ba39bc3b98e2f051a12945798e690a82059460d8a0a819b4c5405d40c3816a02ec25380bb0316128407740b5812a062c04e95930766070c01e81df008e022409c802b09e659cc10180b50656256c20b914b061e4a0205ac0952b26017402390bf21d641fc8589741039102260c5809d076602240a8409d9cce023604a80b5012502266cf8095008e04d4044835d0119022609a835d03860ecc09a803d09a20d1402380a501120272052c27b1e65027601e85590092022c4978265025210bc0088202811300f42ac8089024609b41388013013902360e183b30c260a8c6cf803d09a2611a014c0e7065600a47aa8f6d09c201743ee8f6f0fbe206c067853d1e66002c10e89da80df028406c813901b201bc04a80bb035608bc04688090fee0fe4ba5408d835601bcba5873302ba4f9c046839504420e3c04880950176039c24e828d018609bc01f81af014901be0898095017606ac07380a1029e04e4725822f00de127406184e10fba201c9f3839529260882037c1ab045e024472580950176039c0ae81810e66059440493d50fee204420f9793082e0f0c1da83c100de0a4450a89b7141a0334a15415f8e6605942c194aa80bf0cac012827b043a039c003800303a61fe400487e100bd001e073881f10421fe43f1853d000e076a066c0330376033460b810b070e526a00cc01902bd00ee00c803a854f006436a429b803229da14bc01914b90a5600c961a851f00646e4428b8032372a144c01920cd0a1600c8fc885070064821428180323f9213fc019203d09f600c8db884d3006480e426380323ee2130c0191f69097e00c8fae84af00647d8425380323e72127c0191f3d092e00c8fa4848f00647d3424580324112120c019207108f600c8fc2847700647df423780323f3a11ac0191f8108ce00c8db0845f00647e2422d80323ef2115c0192045089e00c9030844b006480242238032402a110c0192011086e00c8e9c843300647d44217803236f2109c0192081083e00c8fec841700646e14209803236ea103c0191fd5080600c8fee83ff00646da41f580323fd20f9c0191f4107c600c8db283db00647f441eb80323f520f3c0191d55079600c8ea683c300646c641d980323ab20e8c0191d35073e00c8c80839b00647e641cb8032415a0e3c01920c9071600c906a8383006474c41bf80323eca0dcc0191f6d06ae00c8faa8353006475441a780323a920d2c019204d067e00c9076833b0064809419980323f9a0c9c01920bd064600c9068831f0064829418d803240aa0c2c019206905fe00c8fd682f700647ef417980323f6a0bbc0192005)))) (q (q (ReplayFast.packedGroup 6 0x84b39804100a600240a2822701fe088c13d82af0082014c0228069004259cc0308009028a03fc10e866705ae2944037802100a60104b39804500d20184004818b049a575c03240098cce0b5c0048201044a09d403540098cce0b5c00482af04ee002c1278105043a0cac528966d15b9002e20b8adf0e2e534452889cd043a039c0f94009804605cc0b6820701ce087413d832b000e017c0ea81d3088e002400587f480d3008455f40458042199c03481330fb20104029804500d201bc24b8133026e01b403e80212ce64c6c12680830d461c4c3404083849a199c32f86610dee108cb8a85b5074e549c16d835f069a042c04180e7037e125410c824303e5020e4e589c50cd2271a038c047012901b60208053008a01bc0348497026e04cc010869f05f2198439b806d00e20874489827b0272089a038c1f301b61254073810109c21f8c07f887708420ce4081406d8042199c9f79566808b01a409b813300fa0104029802100de05fc127806d0d3e4fe417c9555092a0114082813f043a0cac233807f0c862bd2036c07d019601a409b804100a60084b39806f0cce0464343822900da1a8c0ee8045101d01b6029806f00d2125c03e8169026e05fc0108667087e07b420c875d01562afc022406980d201f40208053004259cc037806d283a01c40bd822701fe105c10e8497050a05ec0ac818102ca280438b8a0e80e301bc010941d00d201f402080532ce6199c0a58497084203e421f82c70126198434f824d263629845298a5714c61bb41e1871306d101a603e804100a60084b39806f0cce01b4038941d0106125c210843f00d20b1c3b780930cc21a7c08a824d2636166c5018a9d0f022a6a049c7432c85020e113827b01fd01c603e807102f501f60378667283a103a038c0530042199c0a2814b0fb20112036c14300da053c0bd406d8082014c037840d0cce5074010814f27de03fc0e2956704de087420e83d5123501a672c827b020501160bf827b02090106029804102960112020c053004259cc037866700d201040f8941d081e0a5c16b811f00d70abc496404180a6011402980212ce601a41048417031601bc020806b0d4610fca0e811b049a07fc14b850e80d7046c34382090cce125410b85e708ca165408f8195049a07fc14b88d88083014c010967300d2082420b806f0cce1a7c035803300e258ec09c811f0e6e08cc1578277008101ae037869f00a60084b3980690412105c09581ff052e0cac09c82330ee622a408f406980a6053c02240618042594a029c053283a083a029c02100de014c030827f0d3e198443c87430f610186037802104560184034405380a6053c13f405380a607ac0bb80212ce609f40fe809d04961c4404f4061ace6090c13e4053804259cc13e806f02860182010c05300420514035406180c201a624a815280c304f4125817703fa00fc3b5812d046900860378053027a062c14f828d054209cc03295d7018a125403080690042047c0ba80a902e100860d8839f105e20749f5811b037e008410e832b00a901a610381ff1e22116408040538126016c0348053008901861008225030a178c0c6405380de024c02d829f0542052c029869f090e224403e849700c21a5c2d0876f010610fc5c480db04ae0cac61a405380de024c0a580690cce125414f828d05420454242859b0d2e01b421f8053020a05cc08c85e3027d014e33382d700a61dbc4a182af040e0894195816c80d3024c02d806f03d609fc0068487090a01a2002c4730009024e333828d05ae0a7c150806f012604141078201040e07fc20b82af12861c5c21f8915092e4c6c06d84952ffe040491581f481270a34150806f012607f41048225073e20bca3a849527ee0632049c28d012609f404b822b02ee1b9404fc235027209fa04bc09304fa07ac14f82a100de12540a98467007e027412580e7013e5ffc04b82692bce131c162409f84fa07ac12580e705361dbc21f88e9021a5a342418b80813b052c13f4097892e5ffc0b584df04d1024e333828d05ae0a840378093042a087c10e811b023e1a7c24a82af042e0b8421f8541092e5ffc0ad84f901be137c4a44093851a01bc04982af02e6047c04b849502e1025e13993f708ce1f6c027886b0cd60bfa049c667051a0b5c14f82a100de245412687170d3e250c278841703da5ffc032408d800e0152037c0d9028a052c037817880f709f442281fe80eb396461a817f01fa08f2031c22d020a036c07e810280a71dbc4ad404f807e008c20b94b300c500be02b8075013e073c050807b03ca02740f3804f03520234017848500a603740e881c105ae0abc04b844d0bce11945a890370be902360d48075014202740f3807b03ca078424a80930436031c0ec83910119024e05081d10126025e24a821a812701ec0f2809d03ce1a1c1148075014211ccb9385e708b221cc0e087d52bb202b203dc0a1014a166c24c81e7009e0fa40d440758142025c050809300ae06a4050859b00f61a9cc1891d703c201d410d811104860792054c687056d01ee050807b03ca029424181a90d3e60d402b40a5813a013c0f3409d8932028203dc0a100f6025e02780938932079a046c497034d01ee0d481d100ae044410f85c500ea086c23280a1032e079c2f38687074a189424b84c31142069ca0988490ce21d740ec4075892a) (q (ReplayFast.packedGroup 6 0x50541cf938880570074844814521c500760228011000e008400e803b0532010400483b3007a00ccaa7802b094a010c89f912d22ee09e420d89d2808b00440038021003a00ec14c8041076600f4004968d2a9e12940158043227e44b48bb82790656106c579404380ba010c92f926101fa4962021c09100060fe43f993d52b1a014494e40418022001c010801d0076062c001805b076600f4020954f28c1010600883b30eaa001c010801d007600240c58033008212840424041800e0044020913f225a09e43234041801200440c5805d0082497c06784a1248d0106048800307f20cac3f989cf27aa09e4ac684a5253900ee001922d2502452c38890be8067000c073802ba16241fc028909e803b00440108a690006105c16f80070766062c01e8033003a078c3aa968d123623a410e80e7213d007600880070042062c1d9803d05be105c534803300120074015942b0e9219644b284a500f252fa015c011082e000c00380210766062c01e801d12b60c6c16f8a690066016c02e8009085e25f41d88adb155e101437684a1094a1b4c368872912fe0d6c1ac90cd05c2250c27d85f71236195c015897112ee08744ba84b70091007600182df00b6062c02e83b30e2e10fca68874900822abc21c801d069a0e0c01d40418316000c02d83b305be534421f871707fa0ffc00e803b8076245c171893e803b000c16f805b00ba258400e869d14ce332a01dc03b077a24a4171895480771c1448c4033876608e449987490eaa50fc1be4021800e00441d98009051a059ca0e80f90042062c019841711524fbc45a8a7f2ba614c421f823912b60f1c4be4033800648b48a590bf094a0fe497197470fe50086146800902ce13cc0038011076600840a282c3116a399c020925725c2087413d8912804300441d980f90012059c14684f3000e47148448e09233a018c195827b02aa01fc12687170ad629c45794007825a04e48fb81330022000c010813925c2105c87180e7006604e48718011000600849708417283a01840229257091e001c02f827b0d7100ce010813925c201749c4812d0046004494d8a6500860abc019829f0076014a031c389238901860108139025a00448fb90e325c2039c0eb405385de20e441d882d28ea538c12e403b842a01749c4803b25c24a6c11493850ba604940fb938b035e03ca021c043008b495c10e92e08087008c8fb90e324ae4a6c247808c804304e4004812d00ba1284010401da17e427c858850521d5004600e80112e95010631e824c80434e240679350803b00240088e4b094200244278e670292050c09b84a523ee438c9a880d301ce2024a3a84e08023126c004400b80863a0a004c1970012002ca0e810e8017002400e800900260a2c00880210332039c0e1800b014603e412087552d1a50e4b36833d068a06741a586c104f20eb417d8299034a087420b89c0804300240a28190801700240058241003b053c0c8400b80125074087801107660cac00581a5053200740db819c803b0024a0e867f02720642005c009283a043c008832b00260a2c16f821d04f6002c00982d709de0a34529400b801218a40ce8009283a043c009828b043a0044195801f0016015441087e3092a4fdc12240138022002400596732be613cc139829f0542065c0d2819d021e0904012832b03620084020801d00260e3c08e821f03a6206440f941510aa096c1e483cf05ca106439b898d0d46067a020c413001259cc15081970482004414f810f065613cc0ce82730082170430e881f10aa0f241ca8191027208da020c00900160044b39829f0542065caf981a5004209040879629023a224434f94690f721972010c10f2ce6028caaa81df07d61a5c24284870326047426382b0803b004c08e895f0cb610ba009c00b1122256c20b8419033216b40cf4011832e00240c8814b0371002e02e818e801301bc0048299114e570c353801300161c34135826f057e617c09c825f001601bc00495c300260a6413786a70e1a09ac15f985f07be04e4113806f0012211400598210b821a9c38695c300260a64137826b057e617c09c80ff092a019caf9817b0416084c07393e908ce071c0f784ff0395002e03780092be6199c005818b028a0d1c032400b801601bc00486a7114e211414c8667002204e424b954f0302068c00e81f3049e091c0b6825304ae098c13c816512810076004806f05320044aa78497001604e4422807500c6002c0048011027201bc24b82992a9e010416f95f3003a0cac13c8020808305cc11d816101fa0482010c00b0012004403786a7114e211414c85032be6199c040810d00ca0a9c4e7401d80f6047c119830f0411004600495f3041605ec00e800900de1a9c45388450532002c28195f301ce03fc1138223065609e44e7810d092e1254008821327d2071a008c00b00de002445381552b86004435382990cce5ffc039401d80de0024453825e801701bc00488a7029e097c00495f3029e082c0378009108a04dc0a7814301fe570c00e817b04460a140d88091092e12540ac82130e6600fcad5400980d20024010800b029e03fa010c009008a014c157806080170104029806f001201a4333804505ae0084b39800b00c3053c111400b843a008c1cf8275105e294440e824d10fa1a7c2e08aeb0cca1e643448751038900260308069008a) (ReplayFast.packedGroup 6 0x1740068f711ede015c778871b0262009c00c8ed7098e19ec0488f1f104a197478485c10656004c058942d010d00d601080350aba005c004800d00ba0004725836f1ede015c778868702623b5c33d8f1f104a1974aaa8f09043e0cac5428029001e002400080171ee200ec02185d72a61010e02e8009008a010c9898788808b017400487cb0f8e1c941a5877900875f6c2ad403b80ba1974b8d87890de21c941a583852a5900d6010800900023daa012c0090002016200bc74900d5002e102803480070084001800900ba00040348749007a002c2d295c90f821e2421a95270da61b0406480130cc2244401d84d7008a003c0198430801700f403487490012000402e80030cc219742e995550076005c009800a802f392c25c87c28017002c02980550692013402183fd080209c400b804a80070084004800100ce008472580090002017403680030b4a167400c80630072009447988f5001a3dbc7788669082e01943d788fa8007008472587490012000402e8461007a198432e87890ab609cc2e085d30dfa1b4c26184d70006008c00680571e12112c10e872c80db18bca98806b804201a6004800100cf3dc401e802100f1019600d818b001200e403088e880c7006c7784047869a0d2c023405b80423d9201cc05b021900d602d80388067016c019402980b600a2001c4890005003e01a800280170e140054005800a003a01bc03727e9009627e8024802b507400a406180125e1200ec03d00390116022982280af002475e404f8012000201bc229001d0096004805b006d003e010800c801300240098f550012004c0a5935080130024006c025001e0142004c06100ae0024027814b00c2014402b8009009e006c9fb87db0ffe01740118f6f007a3da4961802f09a6504c7b8800d03d1013e7b3801b27ee1f6c43587e3107a0874028805d08ce004413d8501009e4e24335964c80130144031885900c2014402e80570036008c0a58c9f19363dbcbda80150012014402e8f6f1e3e018402b80a3029a0264725974100b1018e784814b24ad01860a081fa80b300f47b4402b8056000c01e8f691ede029c7b840579de2052c8fb4007800e026a01ac00705b1002601a800880ab001c2a04053800e148a028c009000e4c52026d4d50011012e04580088093001c06b4047800e0b52022c2cd0011010e00384388083001c21f403b800e0a8a01cc00704a100ce00382488053001c1264025800e3cca006c75d0b065dea003c00909360094422800d004a00a40a18e4b0012059c0038047000645cc94f925d01ea04f4874402980520022012cf6d001b009416f800f00263d540198009008e000c16f800f00263d5401f80071dae003401e816f2e5e3c7c72580791ee2553c14981411e121dac75e403380120b7c007803d1ed201747b7804700061a943508f7107223daa006c00905be003c0474007801200840068007011e00847b68007801204b401080070053129c01c400d801200340148021008e000c01e812d09423da47b88f6b1eaa129c1c88f6e801b00cc010843b001900ce098800d80420034009803b0d4200ca01dc00d002600ec0108033017a002201dc009005200849cd80cf26b500e62508032806f0c840754029806e04e401480211ed900a6004803705be008408b8047000604ec007954f1c9604c414980991de23c242508028806f01640108007270d00ce0b18008805f0ba400c402d91ea23a417688e08043126c004401389420022006c4a7001301041448009029600ba004c037001201040178145050100260208261001200ec0068041005e04e40ab97670399003602080fa801301040068009005e00b42cd8495090a1264025983107b259cc42283090886529c03b804d021217d41f0861900410026016849900820034009800301ce0024019802f108a041c9f48282806701040068021805a00e40724013892a00b2006c041005a003424a8003007600bc0108283007e119cab487dd100e1ccc09c81cc801b0104016859b007612140068033005e04e40a784b3025e00840e68e5501fa1cccba08013101a03b435488212926039414a83f5020d00ce24c802c801b00b4242849900b600b400681a480631b5c36184d6805b01bc0174009805e0024097400b869a0e042184003800600bc24d8d9e8007002c001800f1cd9002e24d8030800700c4001849b1cd9000e016800b0936000a005c02d0016052c019400b801600b41688e3080830024017403d894a00ee0178497094a01ba01bc2890012015a019c49b0001004e00980f080630024147402d80120782015c071006d009616f800f1ecd00860048156803b02dc0388e68801f000401895c302964b82001c001027a000c8fb814b0001000e00080070006052c8b640038022000c02d82df04aa000409e800707660e54a0e800f0e2e50fc00e821d12310076004805d01120042007c011072a105c4b2941d0022000c02d841705be0954003805d076600241d58aaf080a12948668943055e497c9c8821d02ca2812000d41d0042001c02e8011003a00ac0078411233a46c401382c9065609e43b5882f0fee20744df8001098600b4704400f830e008400781452535003e0a2802b00ba004401292e100120044003802107660a64ae1800f1ae62abc0d9916c804b009419582df006e399c10e80551032))) (q (ReplayFast.packedGroup 4 0x23ec2b2864503421e7a008c00306d60decb698270800f000c002869f007a3da4005869d1ee2015c778800701ce057c2c18ed712e604ec020400b8006001434f80131eaa00fc34e80570afa002c017859f1de2119c00380e72ad21f84a47819a8017000c002869f002600f47aa83db00ad0016009802300060dac0108f6f1ed600dc7aa40038042000c01e8005076600440da40058006051c00183b300223bc4005800310f20014006801b00ba002403280610072005447a829d05d6238a002c00d0036000ca98800b00ba1d44c34859d000a1f2c14e871b007a00a4b8d8779041a0b8200ac00d003600240328061007200b447a82e511ca011c10280328017000c1f28005ad72000e00b802503160084004801b007a01ac3bd8027000a018401c88f911ea00543de87af000623dc47d86e10e561cec46888cd1186216c37f876111c223941c0800a802b062c00d80090072018402e8019000223bc2c08f68800b00940358021001a006c72580090002017400b859d264a130ca98866104e63dbc02b805f1e12209400a80051e3d009e0358017004a00840068e4b082e002401e805d00ca61a42ce952713021f2a012c02700420092013c021004e1574004800100f200d42d28f70806b00240008ef0804f005c01a800300420dbc72580090002) (q (ReplayFast.packedGroup 3 0x14001800f0042018a001c021000e0014001836b0092018c01e85a50026002c9a5932480173dac02d8f5508d2018c00e84df00ae3dbc004848b098e4d345fb80310bdd001e001869f000e004c7aa400780b60014001869f0d3a018c1b5802a800b000c002869f00263d54233836b1ede1a747b8803d1ed21d74005800d000e004407080152efa58740d640158bf2267c4c8863b0c6a191432489a3135226cc49586e30bd2096410e84e88023001c00180050d3e004c7aa846706d63dbc34e8f71007a3da43ae800b007e015c00f800d0d0613843f187db116621acba795e71e3e13740988ed701221f340d780111322) (ReplayFast.packedGroup 0 0x42000c004805100023d9a001c02100a2000c010804e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38541 : (runProg 6 (evenMask 217) (s38541,get4 s38541 0) p38541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7094,(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z5193,(R Z7467 u40 40),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z5760,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,Z6780,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3727,(R Z7182 u46 46),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1125,Z5345,(R Z7570 u40 40),Z1125⟩,⟨Z1854,(R Z6032 u6 6),Z1854,Z1854⟩,⟨(R Z2854 u117 117),(R (R Z6871 u46 46) u54 54),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨Z606,(R (R Z4770 u8 8) u72 72),(R Z7281 u46 46),Z606⟩,⟨Z1232,Z5447,(R Z7677 u46 46),Z1232⟩,⟨Z2225,Z6322,Z2225,Z2225⟩,⟨(R u121 Z2982 121),(R Z6946 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z772,(R (R Z4859 u8 8) u72 72),Z7381,Z772⟩,⟨(R u91 Z1425 91),Z5598,(R Z7802 u40 40),(R u91 Z1425 91)⟩,⟨Z2442,Z6694,Z2442,Z2442⟩,⟨Z3267,(R (R Z7023 u6 6) u46 46),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7113,(R u1 Z38 1)⟩,⟨Z1003,Z5235,(R Z7487 u54 54),Z1003⟩,⟨Z1629,Z5782,Z1629,Z1629⟩,⟨Z2667,Z6799,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z450 65),Z3793,Z7208,(R u65 Z450 65)⟩,⟨Z1141,Z5374,(R Z7610 u40 40),Z1141⟩,⟨(R u103 (R u101 Z1997 101) 103),(R Z6073 u6 6),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2898,(R Z6894 u6 6),Z2898,Z2898⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4793 u8 8) u72 72),(R Z7304 u54 54),(R (R Z644 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5496,(R Z7707 u40 40),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2241,Z6398,Z2241,Z2241⟩,⟨Z3100,(R Z6964 u6 6),Z3100,Z3100⟩⟩,⟨⟨Z809,(R (R Z4890 u8 8) u72 72),(R Z7405 u46 46),Z809⟩,⟨Z1481,Z5636,(R (R Z7820 u46 46) u54 54),Z1481⟩,⟨Z2475,(R Z6724 u6 6),Z2475,Z2475⟩,⟨Z3284,Z7039,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R Z7139 u46 46),(R u1 Z99 1)⟩,⟨Z1032,Z5276,(R Z7519 u54 54),Z1032⟩,⟨Z1657,Z5852,Z1657,Z1657⟩,⟨Z2688,Z6824,Z2688,Z2688⟩⟩,⟨⟨(R u78 Z504 78),Z3859,Z7231,(R u78 Z504 78)⟩,⟨Z1177,Z5401,Z7634,Z1177⟩,⟨(R (R Z2112 u97 97) u109 109),Z6122,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2931 121),(R (R Z6911 u6 6) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4814 u8 8) u72 72),(R Z7326 u46 46),(R u78 Z710 78)⟩,⟨Z1356,Z5535,Z7725,Z1356⟩,⟨Z2266,Z6474,Z2266,Z2266⟩,⟨Z3187,(R Z6981 u6 6),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z875 65),Z4941,Z7423,(R u65 Z875 65)⟩,⟨Z1511,Z5685,(R Z7849 u54 54),Z1511⟩,⟨Z2541,Z6741,Z2541,Z2541⟩,⟨Z3311,Z7056,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3632,Z7157,(R Z163 u8 8)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5325,(R Z7545 u40 40),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R (R Z2803 u102 102) u117 117),Z6852,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z565,(R (R Z4735 u8 8) u72 72),(R Z7265 u40 40),Z565⟩,⟨Z1206,Z5421,(R (R Z7661 u40 40) u46 46),Z1206⟩,⟨Z2188,(R Z6210 u46 46),Z2188,Z2188⟩,⟨(R u57 Z2947 57),(R (R Z6929 u6 6) u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,(R (R Z4834 u8 8) u72 72),Z7352,Z726⟩,⟨(R u91 Z1391 91),Z5572,(R Z7779 u54 54),(R u91 Z1391 91)⟩,⟨Z2389,(R (R Z6607 u40 40) u46 46),Z2389,Z2389⟩,⟨Z3233,(R Z7007 u6 6),Z3233,Z3233⟩⟩,⟨⟨Z918,Z4982,Z7442,Z918⟩,⟨(R u78 Z1538 78),Z5741,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2592 u98 98),Z6759,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3355,Z7077,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R Z7099 u40 40),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z5208,(R Z7471 u54 54),(R u91 Z973 91)⟩,⟨(R u91 Z1592 91),Z5767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2655,(R Z6785 u40 40),Z2655,Z2655⟩⟩,⟨⟨(R u103 Z346 103),Z3752,(R Z7194 u40 40),(R u103 Z346 103)⟩,⟨Z1129,Z5352,(R Z7575 u54 54),Z1129⟩,⟨Z1864,(R Z6042 u6 6),Z1864,Z1864⟩,⟨Z2868,(R Z6875 u54 54),Z2868,Z2868⟩⟩,⟨⟨Z611,(R (R Z4775 u8 8) u72 72),(R Z7290 u54 54),Z611⟩,⟨Z1240,Z5457,(R Z7682 u54 54),Z1240⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6951 u6 6) u40 40),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,(R (R Z4863 u8 8) u72 72),(R Z7386 u46 46),Z776⟩,⟨(R u91 Z1429 91),Z5604,(R (R Z7806 u40 40) u46 46),(R u91 Z1429 91)⟩,⟨Z2462,(R Z6706 u54 54),Z2462,Z2462⟩,⟨Z3271,(R Z7027 u6 6),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3515,Z7117,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1008,Z5246,Z7499,Z1008⟩,⟨Z1642,Z5788,Z1642,Z1642⟩,⟨Z2672,Z6804,Z2672,Z2672⟩⟩,⟨⟨Z475,Z3818,(R Z7212 u54 54),Z475⟩,⟨Z1147,Z5378,(R Z7615 u54 54),Z1147⟩,⟨(R u103 Z2009 103),(R (R Z6080 u6 6) u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2902,(R (R Z6898 u6 6) u54 54),Z2902,Z2902⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4797 u8 8) u72 72),Z7309,(R (R Z670 u69 69) u109 109)⟩,⟨Z1307,Z5510,(R Z7712 u46 46),Z1307⟩,⟨Z2245,(R Z6418 u40 40),Z2245,Z2245⟩,⟨Z3105,(R (R Z6968 u6 6) u54 54),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4897 u8 8) u72 72),Z7409,(R u78 Z819 78)⟩,⟨Z1493,Z5648,Z7828,Z1493⟩,⟨Z2479,(R (R Z6728 u6 6) u54 54),Z2479,Z2479⟩,⟨Z3294,Z7044,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7145 u40 40),(R u65 Z115 65)⟩,⟨Z1036,Z5296,Z7532,Z1036⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5859,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2692,Z6830,Z2692,Z2692⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R Z7235 u54 54),(R u27 Z522 27)⟩,⟨Z1182,Z5405,Z7638,Z1182⟩,⟨(R u34 Z2137 34),(R Z6158 u54 54),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2935 121),(R Z6915 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4818 u8 8) u72 72),Z7330,(R u78 Z714 78)⟩,⟨(R u91 Z1378 91),Z5540,(R Z7730 u54 54),(R u91 Z1378 91)⟩,⟨Z2270,Z6506,Z2270,Z2270⟩,⟨Z3198,(R (R Z6986 u6 6) u46 46),Z3198,Z3198⟩⟩,⟨⟨Z887,Z4949,(R Z7428 u46 46),Z887⟩,⟨(R Z1521 u14 14),Z5712,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2563 u54 54),(R Z6745 u54 54),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3315,(R Z7062 u46 46),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3639,(R Z7161 u46 46),(R Z167 u8 8)⟩,⟨(R Z1089 u69 69),Z5329,Z7550,(R Z1089 u69 69)⟩,⟨Z1826,Z5982,Z1826,Z1826⟩,⟨Z2811,(R Z6858 u40 40),Z2811,Z2811⟩⟩,⟨⟨Z578,(R (R Z4740 u8 8) u72 72),(R (R Z7269 u40 40) u54 54),Z578⟩,⟨Z1214,Z5426,(R Z7665 u40 40),Z1214⟩,⟨Z2197,(R Z6224 u54 54),Z2197,Z2197⟩,⟨(R u57 Z2951 57),(R Z6933 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z732,(R (R Z4845 u8 8) u72 72),(R Z7367 u54 54),Z732⟩,⟨(R u27 Z1395 27),Z5578,(R (R Z7784 u46 46) u54 54),(R u27 Z1395 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6616 u40 40),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3246,(R (R Z7011 u6 6) u40 40),Z3246,Z3246⟩⟩,⟨⟨Z924,Z5012,(R Z7455 u46 46),Z924⟩,⟨(R u78 Z1542 78),Z5746,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2606,Z6763,Z2606,Z2606⟩,⟨Z3384,Z7081,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R Z7104 u54 54),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z5216,(R (R Z7476 u46 46) u54 54),(R u91 Z982 91)⟩,⟨Z1603,Z5771,Z1603,Z1603⟩,⟨Z2659,Z6789,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z411 1),Z3756,Z7198,(R u1 Z411 1)⟩,⟨Z1133,Z5363,(R Z7597 u40 40),Z1133⟩,⟨(R Z1868 u98 98),(R Z6054 u6 6),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2888,(R Z6884 u6 6),Z2888,Z2888⟩⟩,⟨⟨Z615,(R (R Z4783 u8 8) u72 72),Z7295,Z615⟩,⟨Z1249,Z5463,(R Z7686 u54 54),Z1249⟩,⟨Z2233,(R Z6369 u40 40),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6955 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z4867 u8 8) u72 72),Z7394,(R (R Z798 u8 8) u14 14)⟩,⟨Z1449,Z5609,(R Z7810 u40 40),Z1449⟩,⟨Z2466,(R Z6715 u6 6),Z2466,Z2466⟩,⟨Z3275,(R (R Z7031 u6 6) u54 54),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R Z7122 u46 46),(R u65 Z66 65)⟩,⟨Z1021,Z5261,(R Z7506 u46 46),Z1021⟩,⟨Z1648,Z5804,Z1648,Z1648⟩,⟨Z2677,(R Z6812 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R Z484 u14 14),Z3823,(R Z7219 u40 40),(R Z484 u14 14)⟩,⟨Z1155,Z5383,(R (R Z7620 u46 46) u54 54),Z1155⟩,⟨Z2054,(R Z6088 u6 6),Z2054,Z2054⟩,⟨Z2906,(R Z6902 u6 6),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4801 u8 8) u72 72),(R Z7314 u46 46),(R u78 Z701 78)⟩,⟨Z1330,Z5518,Z7716,Z1330⟩,⟨Z2255,Z6434,Z2255,Z2255⟩,⟨(R u121 Z3138 121),(R Z6973 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4901 u8 8) u72 72),(R Z7415 u40 40),(R u1 Z836 1)⟩,⟨Z1498,Z5655,(R (R Z7834 u46 46) u54 54),Z1498⟩,⟨Z2483,Z6732,Z2483,Z2483⟩,⟨Z3301,Z7048,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3599,(R (R Z7149 u40 40) u54 54),(R u65 Z125 65)⟩,⟨Z1040,Z5313,(R Z7536 u54 54),Z1040⟩,⟨(R (R Z1786 u33 33) u39 39),Z5869,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2698,Z6834,Z2698,Z2698⟩⟩,⟨⟨(R u91 Z546 91),Z3876,Z7241,(R u91 Z546 91)⟩,⟨Z1190,Z5410,Z7642,Z1190⟩,⟨Z2155,Z6174,Z2155,Z2155⟩,⟨(R u121 Z2939 121),(R Z6919 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z718 78),(R (R Z4822 u8 8) u72 72),Z7338,(R u78 Z718 78)⟩,⟨(R u91 Z1382 91),Z5546,(R (R Z7770 u40 40) u46 46),(R u91 Z1382 91)⟩,⟨Z2275,Z6582,Z2275,Z2275⟩,⟨Z3204,(R Z6990 u6 6),Z3204,Z3204⟩⟩,⟨⟨Z901,Z4954,Z7432,Z901⟩,⟨(R Z1526 u14 14),Z5716,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2578,Z6750,Z2578,Z2578⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3647,Z7168,(R Z189 u72 72)⟩,⟨(R (R Z1094 u69 69) u117 117),Z5334,(R Z7555 u46 46),(R (R Z1094 u69 69) u117 117)⟩,⟨(R u34 Z1833 34),Z6002,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6862 u40 40),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z589,(R (R Z4745 u8 8) u72 72),Z7273,Z589⟩,⟨Z1223,Z5431,Z7669,Z1223⟩,⟨Z2207,(R Z6262 u40 40),Z2207,Z2207⟩,⟨(R u121 Z2974 121),(R (R Z6938 u6 6) u40 40),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z754,(R (R Z4851 u8 8) u72 72),(R Z7373 u40 40),Z754⟩,⟨(R u27 Z1399 27),Z5584,(R Z7791 u54 54),(R u27 Z1399 27)⟩,⟨(R u103 Z2413 103),(R Z6626 u40 40),(R u103 Z2413 103),(R u103 Z2413 103)⟩,⟨Z3258,(R (R Z7015 u6 6) u40 40),Z3258,Z3258⟩⟩,⟨⟨Z929,Z5021,Z7459,Z929⟩,⟨(R u27 Z1560 27),Z5750,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2642,Z6768,Z2642,Z2642⟩,⟨Z3390,Z7086,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,Z7109,(R u65 Z31 65)⟩,⟨Z992,Z5224,(R Z7480 u54 54),Z992⟩,⟨Z1621,Z5775,Z1621,Z1621⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z437 65),Z3773,Z7203,(R u65 Z437 65)⟩,⟨Z1137,Z5370,(R Z7605 u40 40),Z1137⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6069 u6 6) u40 40),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨Z2893,(R Z6888 u6 6),Z2893,Z2893⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R (R Z4787 u8 8) u72 72),Z7300,(R (R Z639 u5 5) u14 14)⟩,⟨(R Z1253 u72 72),Z5490,Z7700,(R Z1253 u72 72)⟩,⟨Z2237,(R Z6378 u46 46),Z2237,Z2237⟩,⟨Z3076,(R Z6959 u6 6),Z3076,Z3076⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4885 u8 8) u72 72),Z7399,(R Z802 u8 8)⟩,⟨Z1457,Z5616,(R (R Z7816 u40 40) u54 54),Z1457⟩,⟨Z2471,(R Z6719 u6 6),Z2471,Z2471⟩,⟨Z3280,(R (R Z7035 u6 6) u54 54),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7126,(R u1 Z89 1)⟩,⟨Z1028,Z5270,Z7513,Z1028⟩,⟨Z1653,Z5843,Z1653,Z1653⟩,⟨Z2684,Z6820,Z2684,Z2684⟩⟩,⟨⟨Z495,Z3833,Z7225,Z495⟩,⟨Z1164,Z5394,(R Z7627 u54 54),Z1164⟩,⟨(R (R Z2086 u33 33) u45 45),(R Z6098 u6 6),(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨Z2910,(R Z6906 u6 6),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4808 u8 8) u72 72),Z7318,(R u78 Z706 78)⟩,⟨Z1350,Z5529,(R (R Z7720 u46 46) u54 54),Z1350⟩,⟨Z2261,Z6458,Z2261,Z2261⟩,⟨Z3162,(R Z6977 u6 6),Z3162,Z3162⟩⟩,⟨⟨(R u65 Z859 65),Z4925,Z7419,(R u65 Z859 65)⟩,⟨Z1504,Z5660,(R (R Z7840 u46 46) u54 54),Z1504⟩,⟨(R u121 Z2516 121),Z6736,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,Z7052,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7153,Z139⟩,⟨Z1044,Z5317,(R Z7541 u40 40),Z1044⟩,⟨(R u103 Z1796 103),(R Z5954 u6 6),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2794,Z6838,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z555 91),Z3885,Z7247,(R u91 Z555 91)⟩,⟨Z1198,Z5415,Z7656,Z1198⟩,⟨(R Z2168 u98 98),Z6190,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2943 121),(R Z6925 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4826 u8 8) u72 72),Z7342,(R u78 Z722 78)⟩,⟨(R u91 Z1387 91),Z5561,(R Z7774 u40 40),(R u91 Z1387 91)⟩,⟨(R u78 Z2374 78),Z6598,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3209,(R (R Z7003 u6 6) u46 46),Z3209,Z3209⟩⟩,⟨⟨Z908,Z4964,Z7437,Z908⟩,⟨(R u78 Z1532 78),Z5734,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2588 u98 98),Z6755,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3716,Z7173,(R Z193 u72 72)⟩,⟨Z1100,Z5339,(R Z7564 u54 54),Z1100⟩,⟨Z1850,(R Z6018 u54 54),Z1850,Z1850⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6866 u54 54),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z598,(R (R Z4749 u8 8) u72 72),Z7277,Z598⟩,⟨(R Z1227 u8 8),Z5440,(R Z7673 u46 46),(R Z1227 u8 8)⟩,⟨Z2221,Z6302,Z2221,Z2221⟩,⟨(R u121 Z2978 121),(R Z6942 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,(R (R Z4855 u8 8) u72 72),(R Z7377 u46 46),Z760⟩,⟨(R u91 Z1421 91),Z5591,(R Z7798 u40 40),(R u91 Z1421 91)⟩,⟨(R u103 Z2428 103),(R (R Z6662 u46 46) u54 54),(R u103 Z2428 103),(R u103 Z2428 103)⟩,⟨Z3263,(R (R Z7019 u6 6) u54 54),Z3263,Z3263⟩⟩,⟨⟨Z933,Z5029,(R Z7463 u40 40),Z933⟩,⟨(R u27 Z1572 27),Z5754,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2647,Z6774,Z2647,Z2647⟩,⟨Z3417,Z7090,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,Z7095,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z5194,(R Z7468 u46 46),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),Z5761,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2652,Z6781,Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3729,Z7188,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1126,Z5346,Z7571,Z1126⟩,⟨Z1861,(R Z6034 u6 6),Z1861,Z1861⟩,⟨Z2859,(R Z6872 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z608,(R (R Z4771 u8 8) u72 72),(R Z7282 u46 46),Z608⟩,⟨Z1234,Z5450,Z7678,Z1234⟩,⟨Z2226,(R Z6338 u54 54),Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6947 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,(R (R Z4860 u8 8) u72 72),(R Z7383 u46 46),Z773⟩,⟨(R u91 Z1426 91),Z5601,(R (R Z7803 u40 40) u46 46),(R u91 Z1426 91)⟩,⟨Z2445,Z6698,Z2445,Z2445⟩,⟨Z3268,(R (R (R Z7024 u6 6) u46 46) u54 54),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3496,Z7114,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1004,Z5236,Z7492,Z1004⟩,⟨Z1634,Z5783,Z1634,Z1634⟩,⟨Z2668,(R Z6800 u46 46),Z2668,Z2668⟩⟩,⟨⟨Z459,Z3794,(R Z7209 u46 46),Z459⟩,⟨Z1142,Z5375,(R Z7611 u40 40),Z1142⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z6074 u6 6),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2899,(R (R Z6895 u6 6) u46 46),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z647 78),(R (R Z4794 u8 8) u72 72),Z7305,(R u78 Z647 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5500,(R (R Z7709 u40 40) u54 54),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨Z3101,(R (R Z6965 u6 6) u46 46),Z3101,Z3101⟩⟩,⟨⟨Z813,(R (R Z4893 u8 8) u72 72),Z7406,Z813⟩,⟨Z1482,Z5637,(R Z7821 u46 46),Z1482⟩,⟨Z2476,(R (R Z6725 u6 6) u46 46),Z2476,Z2476⟩,⟨Z3288,Z7040,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7142 u54 54),(R u1 Z101 1)⟩,⟨Z1033,Z5293,Z7520,Z1033⟩,⟨Z1658,Z5853,Z1658,Z1658⟩,⟨Z2689,Z6825,Z2689,Z2689⟩⟩,⟨⟨Z509,Z3860,(R Z7232 u46 46),Z509⟩,⟨Z1178,Z5402,(R Z7635 u40 40),Z1178⟩,⟨Z2117,Z6126,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z6912 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4815 u8 8) u72 72),Z7327,(R u78 Z711 78)⟩,⟨Z1357,Z5536,Z7726,Z1357⟩,⟨Z2267,Z6478,Z2267,Z2267⟩,⟨Z3192,(R Z6983 u6 6),Z3192,Z3192⟩⟩,⟨⟨Z883,Z4943,Z7425,Z883⟩,⟨Z1513,Z5700,(R Z7850 u54 54),Z1513⟩,⟨(R u34 Z2551 34),(R Z6742 u46 46),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3312,Z7057,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3633,(R Z7158 u46 46),(R Z164 u8 8)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5326,(R Z7546 u46 46),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u34 Z1820 34),Z5970,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6853 u54 54),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z566,(R (R Z4736 u8 8) u72 72),(R (R Z7266 u40 40) u46 46),Z566⟩,⟨Z1208,Z5422,(R Z7662 u40 40),Z1208⟩,⟨Z2193,Z6214,Z2193,Z2193⟩,⟨(R u57 Z2948 57),(R Z6930 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z727,(R (R Z4836 u8 8) u72 72),(R Z7362 u40 40),Z727⟩,⟨(R u91 Z1392 91),Z5574,Z7780,(R u91 Z1392 91)⟩,⟨Z2392,(R (R Z6608 u40 40) u46 46),Z2392,Z2392⟩,⟨Z3234,(R Z7008 u6 6),Z3234,Z3234⟩⟩,⟨⟨Z920,Z4993,Z7443,Z920⟩,⟨Z1539,Z5742,Z1539,Z1539⟩,⟨(R Z2593 u98 98),Z6760,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3357,Z7078,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R Z7101 u46 46),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5209,Z7472,(R u91 Z977 91)⟩,⟨(R u91 Z1596 91),Z5768,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2656,Z6786,Z2656,Z2656⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3753,Z7195,(R (R Z347 u69 69) u72 72)⟩,⟨Z1130,Z5357,(R Z7580 u40 40),Z1130⟩,⟨(R Z1865 u98 98),(R Z6046 u6 6),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2877,(R Z6878 u54 54),Z2877,Z2877⟩⟩,⟨⟨Z612,(R (R Z4776 u8 8) u72 72),(R Z7291 u54 54),Z612⟩,⟨Z1242,Z5459,Z7683,Z1242⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6952 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,(R (R Z4864 u8 8) u72 72),(R Z7389 u54 54),Z777⟩,⟨(R u91 Z1430 91),Z5605,(R (R Z7807 u40 40) u46 46),(R u91 Z1430 91)⟩,⟨Z2463,Z6710,Z2463,Z2463⟩,⟨Z3272,(R (R Z7028 u6 6) u54 54),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7119,(R u65 Z62 65)⟩,⟨Z1011,Z5247,Z7501,Z1011⟩,⟨Z1643,Z5789,Z1643,Z1643⟩,⟨Z2673,Z6805,Z2673,Z2673⟩⟩,⟨⟨(R Z480 u14 14),Z3820,Z7213,(R Z480 u14 14)⟩,⟨Z1148,Z5379,Z7616,Z1148⟩,⟨(R u103 Z2042 103),(R Z6082 u6 6),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z2903,(R Z6899 u6 6),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4798 u8 8) u72 72),Z7311,(R u78 Z698 78)⟩,⟨Z1324,Z5512,Z7713,Z1324⟩,⟨Z2249,(R Z6419 u40 40),Z2249,Z2249⟩,⟨(R u57 Z3106 57),(R Z6969 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z822,(R (R Z4898 u8 8) u72 72),Z7410,Z822⟩,⟨Z1494,Z5649,(R Z7830 u54 54),Z1494⟩,⟨Z2480,(R Z6729 u6 6),Z2480,Z2480⟩,⟨Z3295,(R Z7045 u40 40),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R (R Z7146 u40 40) u46 46),(R u65 Z116 65)⟩,⟨Z1037,Z5297,(R Z7533 u46 46),Z1037⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5861,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2693,(R Z6831 u40 40),Z2693,Z2693⟩⟩,⟨⟨Z534,Z3868,Z7236,Z534⟩,⟨Z1183,Z5407,Z7639,Z1183⟩,⟨Z2144,Z6162,Z2144,Z2144⟩,⟨(R u121 Z2936 121),(R Z6916 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4819 u8 8) u72 72),(R Z7335 u40 40),(R u78 Z715 78)⟩,⟨(R u91 Z1379 91),Z5542,(R Z7731 u54 54),(R u91 Z1379 91)⟩,⟨Z2271,Z6518,Z2271,Z2271⟩,⟨Z3199,(R Z6987 u6 6),Z3199,Z3199⟩⟩,⟨⟨Z894,Z4951,Z7429,Z894⟩,⟨(R Z1523 u14 14),Z5713,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2568,Z6746,Z2568,Z2568⟩,⟨Z3316,Z7064,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z177,Z3642,(R Z7162 u46 46),Z177⟩,⟨(R (R Z1091 u69 69) u117 117),Z5330,(R Z7552 u46 46),(R (R Z1091 u69 69) u117 117)⟩,⟨Z1827,Z5986,Z1827,Z1827⟩,⟨Z2813,(R Z6859 u40 40),Z2813,Z2813⟩⟩,⟨⟨Z580,(R (R Z4741 u8 8) u72 72),(R Z7270 u40 40),Z580⟩,⟨Z1216,Z5427,(R Z7666 u40 40),Z1216⟩,⟨Z2198,Z6234,Z2198,Z2198⟩,⟨(R u57 Z2952 57),(R Z6934 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z733,(R (R Z4847 u8 8) u72 72),(R Z7370 u40 40),Z733⟩,⟨(R u27 Z1396 27),Z5579,(R Z7785 u46 46),(R u27 Z1396 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6618 u40 40) u54 54),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3247,(R (R Z7012 u6 6) u40 40),Z3247,Z3247⟩⟩,⟨⟨Z925,Z5013,Z7456,Z925⟩,⟨(R u78 Z1543 78),Z5747,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2616,Z6764,Z2616,Z2616⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z7105,(R u65 Z22 65)⟩,⟨Z985,Z5217,(R Z7477 u46 46),Z985⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨Z2660,(R Z6790 u54 54),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z415 1),Z3757,(R Z7199 u54 54),(R u1 Z415 1)⟩,⟨Z1134,Z5366,Z7598,Z1134⟩,⟨(R Z1870 u98 98),(R Z6058 u6 6),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2889,(R Z6885 u6 6),Z2889,Z2889⟩⟩,⟨⟨Z616,(R (R Z4784 u8 8) u72 72),Z7296,Z616⟩,⟨(R Z1250 u72 72),Z5464,Z7687,(R Z1250 u72 72)⟩,⟨Z2234,(R Z6370 u40 40),Z2234,Z2234⟩,⟨Z3052,(R (R Z6956 u6 6) u54 54),Z3052,Z3052⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4869 u8 8) u72 72),(R Z7395 u54 54),(R (R Z799 u8 8) u14 14)⟩,⟨Z1450,Z5611,(R (R Z7812 u40 40) u54 54),Z1450⟩,⟨Z2467,(R Z6716 u6 6),Z2467,Z2467⟩,⟨Z3277,(R Z7032 u6 6),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7123,(R u65 Z67 65)⟩,⟨Z1022,Z5264,Z7507,Z1022⟩,⟨Z1649,Z5815,Z1649,Z1649⟩,⟨Z2678,Z6814,Z2678,Z2678⟩⟩,⟨⟨(R Z485 u14 14),Z3824,(R Z7221 u46 46),(R Z485 u14 14)⟩,⟨Z1157,Z5384,(R Z7621 u46 46),Z1157⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6090 u6 6) u54 54),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2907,(R Z6903 u6 6),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4802 u8 8) u72 72),Z7315,(R u78 Z702 78)⟩,⟨Z1331,Z5519,Z7717,Z1331⟩,⟨Z2257,(R Z6438 u54 54),Z2257,Z2257⟩,⟨(R u121 Z3144 121),(R (R Z6974 u6 6) u40 40),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4902 u8 8) u72 72),Z7416,(R u1 Z840 1)⟩,⟨Z1500,Z5656,(R Z7835 u46 46),Z1500⟩,⟨Z2485,Z6733,Z2485,Z2485⟩,⟨Z3302,Z7049,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R Z7150 u40 40),(R u65 Z127 65)⟩,⟨Z1041,Z5314,Z7537,Z1041⟩,⟨(R (R Z1787 u33 33) u39 39),Z5870,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2699,Z6835,Z2699,Z2699⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R Z7242 u46 46),(R u91 Z548 91)⟩,⟨Z1195,Z5411,(R Z7652 u40 40),Z1195⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨(R u121 Z2940 121),(R Z6920 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4823 u8 8) u72 72),Z7339,(R u78 Z719 78)⟩,⟨(R u91 Z1383 91),Z5547,(R Z7771 u40 40),(R u91 Z1383 91)⟩,⟨Z2367,Z6586,Z2367,Z2367⟩,⟨Z3205,(R Z6991 u6 6),Z3205,Z3205⟩⟩,⟨⟨Z904,Z4955,Z7433,Z904⟩,⟨Z1527,Z5718,Z1527,Z1527⟩,⟨Z2580,Z6751,Z2580,Z2580⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3649,(R Z7170 u54 54),(R Z190 u72 72)⟩,⟨Z1095,Z5335,Z7557,Z1095⟩,⟨(R u34 Z1834 34),Z6010,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6863 u46 46),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z590,(R (R Z4746 u8 8) u72 72),Z7274,Z590⟩,⟨(R Z1224 u8 8),Z5432,(R Z7670 u54 54),(R Z1224 u8 8)⟩,⟨Z2217,Z6266,Z2217,Z2217⟩,⟨(R u121 Z2975 121),(R Z6939 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z755,(R (R Z4852 u8 8) u72 72),(R (R Z7374 u40 40) u54 54),Z755⟩,⟨(R u27 Z1400 27),Z5587,(R Z7794 u54 54),(R u27 Z1400 27)⟩,⟨(R u103 Z2416 103),(R Z6630 u46 46),(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3259,(R (R Z7016 u6 6) u46 46),Z3259,Z3259⟩⟩,⟨⟨Z930,Z5022,Z7460,Z930⟩,⟨(R u27 Z1565 27),Z5751,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,(R Z6771 u40 40),Z2644,Z2644⟩,⟨Z3412,(R Z7087 u40 40),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3489,(R Z7110 u40 40),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1000,Z5230,Z7481,Z1000⟩,⟨Z1622,Z5776,Z1622,Z1622⟩,⟨Z2664,Z6795,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3776,Z7204,(R u65 Z441 65)⟩,⟨Z1138,Z5371,(R (R Z7606 u40 40) u46 46),Z1138⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6070 u6 6) u40 40),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2895,(R Z6889 u6 6),Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R (R Z4788 u8 8) u72 72),(R Z7301 u46 46),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5492,(R Z7702 u54 54),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2238,Z6382,Z2238,Z2238⟩,⟨Z3095,(R Z6960 u6 6),Z3095,Z3095⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z4886 u8 8) u72 72),Z7402,(R (R Z803 u8 8) u14 14)⟩,⟨Z1461,Z5624,(R Z7817 u40 40),Z1461⟩,⟨Z2472,(R Z6720 u6 6),Z2472,Z2472⟩,⟨Z3281,(R Z7036 u6 6),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,Z7127,(R u1 Z90 1)⟩,⟨Z1029,Z5272,(R Z7514 u40 40),Z1029⟩,⟨Z1654,Z5849,Z1654,Z1654⟩,⟨Z2685,(R Z6821 u40 40),Z2685,Z2685⟩⟩,⟨⟨(R u78 Z497 78),Z3835,Z7227,(R u78 Z497 78)⟩,⟨Z1167,Z5397,Z7628,Z1167⟩,⟨(R u121 Z2093 121),(R Z6100 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2911,(R Z6908 u6 6),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4809 u8 8) u72 72),Z7320,(R u78 Z707 78)⟩,⟨Z1353,Z5530,(R Z7721 u46 46),Z1353⟩,⟨Z2263,(R Z6462 u40 40),Z2263,Z2263⟩,⟨(R (R Z3179 u46 46) u54 54),(R Z6978 u6 6),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨(R u65 Z862 65),Z4937,(R Z7420 u54 54),(R u65 Z862 65)⟩,⟨Z1505,Z5662,(R (R Z7841 u46 46) u54 54),Z1505⟩,⟨(R u121 Z2523 121),Z6737,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3308,Z7053,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7154,Z141⟩,⟨(R Z1063 u5 5),Z5321,(R Z7542 u40 40),(R Z1063 u5 5)⟩,⟨(R u103 Z1797 103),(R Z5956 u6 6),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2797,(R Z6848 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3887,(R Z7257 u40 40),(R u91 Z557 91)⟩,⟨Z1199,Z5417,(R Z7657 u54 54),Z1199⟩,⟨(R Z2169 u98 98),(R Z6202 u40 40),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2944 121),(R (R Z6926 u6 6) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z723 78),(R (R Z4827 u8 8) u72 72),(R Z7345 u40 40),(R u78 Z723 78)⟩,⟨(R u91 Z1388 91),Z5567,(R Z7775 u40 40),(R u91 Z1388 91)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6602 u40 40),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3211,(R Z7004 u6 6),Z3211,Z3211⟩⟩,⟨⟨Z909,Z4965,(R Z7438 u46 46),Z909⟩,⟨Z1533,Z5735,Z1533,Z1533⟩,⟨Z2589,(R Z6756 u40 40),Z2589,Z2589⟩,⟨Z3351,(R Z7074 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3722,Z7174,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1106,Z5340,(R Z7565 u54 54),Z1106⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨Z2841,Z6867,Z2841,Z2841⟩⟩,⟨⟨Z600,(R (R Z4750 u8 8) u72 72),(R Z7278 u46 46),Z600⟩,⟨Z1228,Z5441,(R Z7674 u46 46),Z1228⟩,⟨Z2222,Z6314,Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R (R Z6943 u6 6) u54 54),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z761,(R (R Z4856 u8 8) u72 72),Z7378,Z761⟩,⟨(R u91 Z1422 91),Z5593,(R Z7799 u40 40),(R u91 Z1422 91)⟩,⟨(R Z2431 u109 109),(R Z6678 u54 54),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3264,(R Z7020 u6 6),Z3264,Z3264⟩⟩,⟨⟨Z934,Z5033,(R Z7464 u40 40),Z934⟩,⟨Z1577,Z5756,Z1577,Z1577⟩,⟨Z2648,Z6775,Z2648,Z2648⟩,⟨Z3418,Z7091,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7096,(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z5197,Z7469,(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z5763,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2653,Z6782,Z2653,Z2653⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3732,Z7190,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1127,Z5348,(R Z7572 u46 46),Z1127⟩,⟨Z1862,(R Z6038 u6 6),Z1862,Z1862⟩,⟨Z2864,(R Z6873 u46 46),Z2864,Z2864⟩⟩,⟨⟨Z609,(R (R Z4773 u8 8) u72 72),(R Z7284 u54 54),Z609⟩,⟨Z1236,Z5452,(R Z7679 u54 54),Z1236⟩,⟨Z2227,(R Z6340 u54 54),Z2227,Z2227⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6948 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z774,(R (R Z4861 u8 8) u72 72),(R Z7384 u46 46),Z774⟩,⟨(R u91 Z1427 91),Z5602,(R (R Z7804 u40 40) u46 46),(R u91 Z1427 91)⟩,⟨Z2454,(R Z6702 u54 54),Z2454,Z2454⟩,⟨Z3269,(R (R Z7025 u6 6) u46 46),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,(R Z7115 u54 54),(R u1 Z43 1)⟩,⟨Z1005,Z5242,(R Z7493 u40 40),Z1005⟩,⟨Z1640,Z5784,Z1640,Z1640⟩,⟨Z2670,Z6801,Z2670,Z2670⟩⟩,⟨⟨Z462,Z3799,Z7210,Z462⟩,⟨Z1143,Z5376,(R Z7612 u46 46),Z1143⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z6075 u6 6),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2900,(R Z6896 u6 6),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z650 78),(R (R Z4795 u8 8) u72 72),Z7306,(R u78 Z650 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5503,(R Z7710 u40 40),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨Z3102,(R Z6966 u6 6),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4894 u8 8) u72 72),Z7407,(R u78 Z815 78)⟩,⟨Z1483,Z5642,Z7825,Z1483⟩,⟨Z2477,(R Z6726 u6 6),Z2477,Z2477⟩,⟨Z3289,Z7041,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3568,Z7143,(R u1 Z103 1)⟩,⟨Z1034,Z5294,Z7521,Z1034⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5854,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2690,(R Z6826 u54 54),Z2690,Z2690⟩⟩,⟨⟨Z512,Z3861,Z7233,Z512⟩,⟨Z1180,Z5403,Z7636,Z1180⟩,⟨(R u34 Z2126 34),(R Z6138 u40 40),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2933 121),(R Z6913 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4816 u8 8) u72 72),Z7328,(R u78 Z712 78)⟩,⟨Z1358,Z5537,(R Z7727 u54 54),Z1358⟩,⟨Z2268,(R Z6482 u54 54),Z2268,Z2268⟩,⟨Z3193,(R (R Z6984 u6 6) u40 40),Z3193,Z3193⟩⟩,⟨⟨Z884,Z4947,(R Z7426 u40 40),Z884⟩,⟨Z1515,Z5701,(R Z7852 u54 54),Z1515⟩,⟨(R u34 Z2557 34),Z6743,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3313,(R Z7060 u40 40),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z165,Z3635,(R Z7159 u46 46),Z165⟩,⟨Z1070,Z5327,Z7547,Z1070⟩,⟨(R u34 Z1821 34),Z5974,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2805 u102 102),(R Z6856 u40 40),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z570,(R (R Z4737 u8 8) u72 72),(R Z7267 u40 40),Z570⟩,⟨Z1210,Z5424,(R Z7663 u40 40),Z1210⟩,⟨Z2194,Z6218,Z2194,Z2194⟩,⟨(R u57 Z2949 57),(R Z6931 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,(R (R Z4838 u8 8) u72 72),(R Z7364 u46 46),Z728⟩,⟨(R u91 Z1393 91),Z5576,(R Z7782 u46 46),(R u91 Z1393 91)⟩,⟨Z2401,(R Z6610 u40 40),Z2401,Z2401⟩,⟨Z3239,(R (R Z7009 u6 6) u40 40),Z3239,Z3239⟩⟩,⟨⟨Z921,Z5000,(R Z7453 u40 40),Z921⟩,⟨(R u78 Z1540 78),Z5743,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2594,(R Z6761 u54 54),Z2594,Z2594⟩,⟨Z3359,(R Z7079 u54 54),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3447,Z7102,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z979 91),Z5210,(R Z7474 u46 46),(R u91 Z979 91)⟩,⟨(R u91 Z1597 91),Z5769,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2657,(R Z6787 u46 46),Z2657,Z2657⟩⟩,⟨⟨Z406,Z3754,(R Z7196 u46 46),Z406⟩,⟨Z1131,Z5361,(R Z7585 u54 54),Z1131⟩,⟨(R Z1866 u98 98),(R Z6050 u6 6),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2886,(R Z6881 u54 54),Z2886,Z2886⟩⟩,⟨⟨Z613,(R (R Z4777 u8 8) u72 72),Z7293,Z613⟩,⟨Z1245,Z5460,Z7684,Z1245⟩,⟨Z2231,Z6358,Z2231,Z2231⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6953 u6 6) u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,(R (R Z4865 u8 8) u72 72),Z7390,Z783⟩,⟨Z1446,Z5607,(R Z7808 u40 40),Z1446⟩,⟨Z2464,(R Z6713 u6 6),Z2464,Z2464⟩,⟨Z3273,(R Z7029 u6 6),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R Z7120 u40 40),(R u65 Z63 65)⟩,⟨Z1013,Z5257,(R Z7504 u40 40),Z1013⟩,⟨Z1646,Z5793,Z1646,Z1646⟩,⟨Z2675,Z6809,Z2675,Z2675⟩⟩,⟨⟨(R Z481 u14 14),Z3821,Z7214,(R Z481 u14 14)⟩,⟨Z1151,Z5381,(R Z7618 u46 46),Z1151⟩,⟨(R u103 Z2043 103),(R Z6084 u6 6),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z2904,(R Z6900 u6 6),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4799 u8 8) u72 72),(R Z7312 u40 40),(R u78 Z699 78)⟩,⟨Z1327,Z5514,Z7714,Z1327⟩,⟨Z2252,Z6422,Z2252,Z2252⟩,⟨(R u57 Z3112 57),(R Z6970 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4899 u8 8) u72 72),Z7411,(R Z828 u72 72)⟩,⟨Z1495,Z5651,Z7832,Z1495⟩,⟨Z2481,(R Z6730 u6 6),Z2481,Z2481⟩,⟨Z3299,Z7046,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7147 u40 40),(R u65 Z117 65)⟩,⟨Z1038,Z5306,Z7534,Z1038⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2695,Z6832,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z541 91),Z3873,Z7237,(R u91 Z541 91)⟩,⟨Z1186,Z5408,(R Z7640 u54 54),Z1186⟩,⟨Z2147,Z6166,Z2147,Z2147⟩,⟨(R u121 Z2937 121),(R Z6917 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4820 u8 8) u72 72),Z7336,(R u78 Z716 78)⟩,⟨(R u91 Z1380 91),Z5544,Z7732,(R u91 Z1380 91)⟩,⟨Z2272,Z6526,Z2272,Z2272⟩,⟨Z3201,(R Z6988 u6 6),Z3201,Z3201⟩⟩,⟨⟨Z896,Z4952,Z7430,Z896⟩,⟨(R Z1524 u14 14),Z5714,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2571,Z6748,Z2571,Z2571⟩,⟨Z3317,(R Z7065 u54 54),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z183,Z3644,(R Z7164 u54 54),Z183⟩,⟨(R (R Z1092 u69 69) u117 117),Z5331,(R Z7553 u46 46),(R (R Z1092 u69 69) u117 117)⟩,⟨Z1828,(R Z5998 u40 40),Z1828,Z1828⟩,⟨Z2815,(R (R Z6860 u40 40) u54 54),Z2815,Z2815⟩⟩,⟨⟨Z582,(R (R Z4742 u8 8) u72 72),(R Z7271 u40 40),Z582⟩,⟨Z1219,Z5428,(R Z7667 u46 46),Z1219⟩,⟨Z2200,Z6236,Z2200,Z2200⟩,⟨(R u57 Z2953 57),(R Z6935 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,(R (R Z4849 u8 8) u72 72),(R (R Z7371 u40 40) u46 46),Z739⟩,⟨(R u27 Z1397 27),Z5580,(R Z7786 u46 46),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),(R (R Z6620 u40 40) u54 54),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3251,(R (R (R Z7013 u6 6) u40 40) u54 54),Z3251,Z3251⟩⟩,⟨⟨Z927,Z5015,Z7457,Z927⟩,⟨(R u78 Z1545 78),Z5748,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,Z6765,Z2623,Z2623⟩,⟨Z3386,Z7083,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,Z7106,(R u65 Z25 65)⟩,⟨Z989,Z5220,(R Z7478 u46 46),Z989⟩,⟨Z1617,Z5773,Z1617,Z1617⟩,⟨Z2661,Z6791,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z417 1),Z3758,Z7200,(R u1 Z417 1)⟩,⟨Z1135,Z5367,(R Z7599 u46 46),Z1135⟩,⟨(R u103 (R u101 Z1985 101) 103),(R Z6066 u6 6),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2890,(R Z6886 u6 6),Z2890,Z2890⟩⟩,⟨⟨Z617,(R (R Z4785 u8 8) u72 72),Z7298,Z617⟩,⟨(R Z1251 u72 72),Z5468,(R Z7697 u40 40),(R Z1251 u72 72)⟩,⟨Z2235,(R Z6371 u40 40),Z2235,Z2235⟩,⟨Z3069,(R Z6957 u6 6),Z3069,Z3069⟩⟩,⟨⟨(R Z800 u14 14),(R (R Z4876 u8 8) u72 72),(R Z7396 u54 54),(R Z800 u14 14)⟩,⟨Z1455,Z5612,(R Z7814 u40 40),Z1455⟩,⟨Z2469,(R Z6717 u6 6),Z2469,Z2469⟩,⟨Z3278,(R Z7033 u6 6),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7124,(R u65 Z69 65)⟩,⟨Z1025,Z5265,(R Z7509 u54 54),Z1025⟩,⟨Z1651,Z5820,Z1651,Z1651⟩,⟨Z2679,Z6816,Z2679,Z2679⟩⟩,⟨⟨Z488,Z3825,Z7223,Z488⟩,⟨Z1158,Z5387,(R Z7624 u54 54),Z1158⟩,⟨Z2064,(R Z6094 u6 6),Z2064,Z2064⟩,⟨Z2908,(R Z6904 u6 6),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4803 u8 8) u72 72),Z7316,(R u78 Z704 78)⟩,⟨Z1344,Z5521,(R Z7718 u46 46),Z1344⟩,⟨Z2258,Z6442,Z2258,Z2258⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z6975 u6 6),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4903 u8 8) u72 72),(R Z7417 u46 46),(R u1 Z842 1)⟩,⟨Z1501,Z5658,(R (R Z7837 u46 46) u54 54),Z1501⟩,⟨(R u57 Z2490 57),Z6734,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z7050 u54 54),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R Z7151 u40 40),(R u65 Z129 65)⟩,⟨Z1042,Z5315,(R Z7539 u40 40),Z1042⟩,⟨(R (R Z1788 u33 33) u39 39),Z5871,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2790,(R Z6836 u54 54),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z550 91),Z3880,Z7243,(R u91 Z550 91)⟩,⟨Z1196,Z5412,Z7653,Z1196⟩,⟨(R Z2165 u98 98),Z6182,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2941 121),(R Z6923 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4824 u8 8) u72 72),(R Z7340 u54 54),(R u78 Z720 78)⟩,⟨(R u91 Z1384 91),Z5548,(R Z7772 u40 40),(R u91 Z1384 91)⟩,⟨(R u78 Z2368 78),(R Z6590 u54 54),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3206,(R (R Z7001 u6 6) u40 40),Z3206,Z3206⟩⟩,⟨⟨Z905,Z4956,Z7435,Z905⟩,⟨(R u78 Z1529 78),Z5721,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2582,Z6752,Z2582,Z2582⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z191,Z3651,(R Z7171 u54 54),Z191⟩,⟨Z1096,Z5337,(R Z7558 u54 54),Z1096⟩,⟨Z1838,Z6014,Z1838,Z1838⟩,⟨(R (R Z2830 u39 39) u53 53),Z6864,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z593,(R (R Z4747 u8 8) u72 72),(R Z7275 u54 54),Z593⟩,⟨(R Z1225 u8 8),Z5433,Z7671,(R Z1225 u8 8)⟩,⟨Z2219,Z6278,Z2219,Z2219⟩,⟨(R u121 Z2976 121),(R (R Z6940 u6 6) u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z757,(R (R Z4853 u8 8) u72 72),(R Z7375 u40 40),Z757⟩,⟨(R u27 Z1403 27),Z5588,(R Z7795 u54 54),(R u27 Z1403 27)⟩,⟨(R u103 Z2425 103),Z6634,(R u103 Z2425 103),(R u103 Z2425 103)⟩,⟨Z3260,(R Z7017 u6 6),Z3260,Z3260⟩⟩,⟨⟨Z931,Z5023,(R Z7461 u40 40),Z931⟩,⟨(R u27 Z1570 27),Z5752,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2645,Z6772,Z2645,Z2645⟩,⟨Z3413,Z7088,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z7111,Z35⟩,⟨Z1001,Z5231,(R Z7483 u54 54),Z1001⟩,⟨Z1626,Z5780,Z1626,Z1626⟩,⟨Z2665,Z6797,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z443 65),Z3786,Z7206,(R u65 Z443 65)⟩,⟨Z1139,Z5372,(R Z7607 u40 40),Z1139⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6071 u6 6) u40 40),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2896,(R Z6892 u6 6),Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),(R (R Z4789 u8 8) u72 72),Z7302,(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5493,Z7704,(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2239,(R Z6390 u54 54),Z2239,Z2239⟩,⟨Z3098,(R Z6962 u6 6),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4887 u8 8) u72 72),(R Z7403 u40 40),(R u78 Z804 78)⟩,⟨Z1467,Z5633,(R Z7818 u46 46),Z1467⟩,⟨Z2473,(R Z6722 u6 6),Z2473,Z2473⟩,⟨Z3282,Z7037,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7137 u40 40),(R u1 Z91 1)⟩,⟨Z1030,Z5273,Z7515,Z1030⟩,⟨Z1655,Z5850,Z1655,Z1655⟩,⟨Z2686,Z6822,Z2686,Z2686⟩⟩,⟨⟨Z499,Z3841,Z7229,Z499⟩,⟨Z1175,Z5399,Z7629,Z1175⟩,⟨(R u121 Z2100 121),Z6112,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R (R Z6909 u6 6) u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4811 u8 8) u72 72),Z7323,(R u78 Z708 78)⟩,⟨Z1354,Z5532,(R Z7722 u46 46),Z1354⟩,⟨Z2264,Z6466,Z2264,Z2264⟩,⟨(R Z3180 u54 54),(R (R Z6979 u6 6) u54 54),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u65 Z866 65),Z4938,Z7421,(R u65 Z866 65)⟩,⟨Z1507,Z5668,(R Z7843 u54 54),Z1507⟩,⟨(R u121 Z2529 121),Z6739,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,Z7054,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z149,Z3619,(R Z7155 u54 54),Z149⟩,⟨(R (R Z1065 u5 5) u53 53),Z5322,(R (R Z7543 u40 40) u54 54),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u103 Z1808 103),Z5958,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2800 u102 102) u117 117),Z6849,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z558 91),Z3891,(R Z7259 u46 46),(R u91 Z558 91)⟩,⟨Z1200,Z5418,Z7659,Z1200⟩,⟨Z2170,(R Z6204 u40 40),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z6927 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,(R (R Z4828 u8 8) u72 72),Z7348,Z724⟩,⟨(R u91 Z1389 91),Z5568,(R Z7776 u46 46),(R u91 Z1389 91)⟩,⟨Z2382,(R (R Z6605 u40 40) u46 46),Z2382,Z2382⟩,⟨Z3219,(R Z7005 u6 6),Z3219,Z3219⟩⟩,⟨⟨Z910,Z4970,Z7439,Z910⟩,⟨(R u78 Z1534 78),Z5736,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2590 u98 98),Z6757,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3352,Z7075,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z300,Z3724,Z7176,Z300⟩,⟨Z1122,Z5341,Z7567,Z1122⟩,⟨Z1852,Z6026,Z1852,Z1852⟩,⟨(R u103 Z2849 103),(R Z6869 u46 46),(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨Z602,(R (R Z4768 u8 8) u72 72),(R Z7279 u46 46),Z602⟩,⟨Z1229,Z5442,(R (R Z7675 u46 46) u54 54),Z1229⟩,⟨Z2223,(R Z6318 u40 40),Z2223,Z2223⟩,⟨(R u121 Z2980 121),(R Z6944 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,(R (R Z4857 u8 8) u72 72),Z7379,Z764⟩,⟨(R u91 Z1423 91),Z5594,(R (R Z7800 u40 40) u54 54),(R u91 Z1423 91)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩,⟨Z3265,(R Z7021 u6 6),Z3265,Z3265⟩⟩,⟨⟨Z935,Z5039,(R (R Z7465 u40 40) u54 54),Z935⟩,⟨(R u91 Z1580 91),Z5757,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2649,(R Z6776 u54 54),Z2649,Z2649⟩,⟨Z3420,(R Z7092 u54 54),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7098,(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z5204,Z7470,(R u91 Z971 91)⟩,⟨(R u91 Z1591 91),Z5764,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2654,Z6784,Z2654,Z2654⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3750,Z7193,(R (R Z326 u5 5) u39 39)⟩,⟨Z1128,Z5350,Z7574,Z1128⟩,⟨Z1863,(R Z6040 u6 6),Z1863,Z1863⟩,⟨Z2866,Z6874,Z2866,Z2866⟩⟩,⟨⟨Z610,(R (R Z4774 u8 8) u72 72),(R Z7287 u54 54),Z610⟩,⟨Z1238,Z5453,Z7681,Z1238⟩,⟨Z2228,Z6342,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6950 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,(R (R Z4862 u8 8) u72 72),(R (R Z7385 u46 46) u54 54),Z775⟩,⟨(R u91 Z1428 91),Z5603,(R (R (R Z7805 u40 40) u46 46) u54 54),(R u91 Z1428 91)⟩,⟨(R (R Z2459 u40 40) u46 46),(R Z6704 u54 54),(R (R Z2459 u40 40) u46 46),(R (R Z2459 u40 40) u46 46)⟩,⟨Z3270,(R (R Z7026 u6 6) u46 46),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3512,Z7116,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1006,Z5245,Z7496,Z1006⟩,⟨Z1641,Z5785,Z1641,Z1641⟩,⟨Z2671,(R Z6803 u54 54),Z2671,Z2671⟩⟩,⟨⟨Z469,Z3800,Z7211,Z469⟩,⟨Z1144,Z5377,Z7614,Z1144⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6078 u6 6) u46 46),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2901,(R Z6897 u6 6),Z2901,Z2901⟩⟩,⟨⟨Z656,(R (R Z4796 u8 8) u72 72),Z7308,Z656⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5509,(R Z7711 u40 40),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2244,Z6414,Z2244,Z2244⟩,⟨Z3103,(R Z6967 u6 6),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4895 u8 8) u72 72),(R Z7408 u54 54),(R u78 Z816 78)⟩,⟨Z1487,Z5646,(R Z7827 u54 54),Z1487⟩,⟨Z2478,(R Z6727 u6 6),Z2478,Z2478⟩,⟨Z3291,Z7042,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7144,(R u1 Z104 1)⟩,⟨Z1035,Z5295,(R Z7531 u40 40),Z1035⟩,⟨(R u34 Z1726 34),Z5857,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2691,Z6828,Z2691,Z2691⟩⟩,⟨⟨(R u27 Z518 27),Z3864,Z7234,(R u27 Z518 27)⟩,⟨Z1181,Z5404,(R Z7637 u46 46),Z1181⟩,⟨(R u34 Z2132 34),Z6154,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2934 121),(R (R Z6914 u6 6) u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4817 u8 8) u72 72),(R Z7329 u54 54),(R u78 Z713 78)⟩,⟨(R u27 Z1377 27),Z5538,Z7729,(R u27 Z1377 27)⟩,⟨Z2269,Z6486,Z2269,Z2269⟩,⟨Z3196,(R Z6985 u6 6),Z3196,Z3196⟩⟩,⟨⟨Z885,Z4948,Z7427,Z885⟩,⟨Z1518,Z5703,Z1518,Z1518⟩,⟨(R u34 Z2561 34),Z6744,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3314,Z7061,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3637,(R (R Z7160 u46 46) u54 54),(R Z166 u8 8)⟩,⟨Z1073,Z5328,(R Z7549 u54 54),Z1073⟩,⟨(R u34 Z1822 34),Z5978,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2806,(R (R Z6857 u40 40) u46 46),Z2806,Z2806⟩⟩,⟨⟨Z576,(R (R Z4738 u8 8) u72 72),(R Z7268 u40 40),Z576⟩,⟨Z1212,Z5425,(R (R Z7664 u40 40) u54 54),Z1212⟩,⟨Z2195,(R Z6222 u54 54),Z2195,Z2195⟩,⟨(R u57 Z2950 57),(R Z6932 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z729,(R (R Z4839 u8 8) u72 72),Z7366,Z729⟩,⟨Z1394,Z5577,(R Z7783 u46 46),Z1394⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6614 u40 40),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3240,(R (R (R Z7010 u6 6) u40 40) u46 46),Z3240,Z3240⟩⟩,⟨⟨Z922,Z5003,Z7454,Z922⟩,⟨Z1541,Z5745,Z1541,Z1541⟩,⟨Z2600,Z6762,Z2600,Z2600⟩,⟨Z3382,Z7080,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,Z7103,(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z5211,(R Z7475 u46 46),(R u91 Z980 91)⟩,⟨(R u91 Z1598 91),Z5770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,Z6788,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z408 1),Z3755,Z7197,(R u1 Z408 1)⟩,⟨Z1132,Z5362,Z7587,Z1132⟩,⟨(R Z1867 u98 98),(R Z6052 u6 6),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2887,(R Z6882 u54 54),Z2887,Z2887⟩⟩,⟨⟨Z614,(R (R Z4780 u8 8) u72 72),Z7294,Z614⟩,⟨(R Z1248 u72 72),Z5462,(R Z7685 u54 54),(R Z1248 u72 72)⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6954 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,(R (R Z4866 u8 8) u72 72),(R Z7392 u54 54),Z784⟩,⟨Z1447,Z5608,(R (R Z7809 u40 40) u54 54),Z1447⟩,⟨Z2465,(R Z6714 u6 6),Z2465,Z2465⟩,⟨Z3274,(R Z7030 u6 6),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7121,(R u65 Z64 65)⟩,⟨Z1018,Z5259,Z7505,Z1018⟩,⟨Z1647,Z5799,Z1647,Z1647⟩,⟨Z2676,(R Z6810 u40 40),Z2676,Z2676⟩⟩,⟨⟨(R Z482 u14 14),Z3822,Z7215,(R Z482 u14 14)⟩,⟨Z1152,Z5382,(R Z7619 u46 46),Z1152⟩,⟨(R u103 Z2045 103),(R Z6086 u6 6),(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2905,(R Z6901 u6 6),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4800 u8 8) u72 72),Z7313,(R u78 Z700 78)⟩,⟨Z1329,Z5517,(R Z7715 u54 54),Z1329⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨(R u121 Z3132 121),(R Z6971 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z830,(R (R Z4900 u8 8) u72 72),Z7414,Z830⟩,⟨Z1496,Z5652,(R Z7833 u46 46),Z1496⟩,⟨Z2482,Z6731,Z2482,Z2482⟩,⟨Z3300,(R Z7047 u46 46),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R Z7148 u40 40),(R u65 Z118 65)⟩,⟨Z1039,Z5309,Z7535,Z1039⟩,⟨Z1773,Z5865,Z1773,Z1773⟩,⟨Z2696,(R Z6833 u46 46),Z2696,Z2696⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R Z7240 u40 40),(R u91 Z544 91)⟩,⟨Z1188,Z5409,Z7641,Z1188⟩,⟨Z2150,Z6170,Z2150,Z2150⟩,⟨(R u121 Z2938 121),(R Z6918 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4821 u8 8) u72 72),(R Z7337 u46 46),(R u78 Z717 78)⟩,⟨(R u91 Z1381 91),Z5545,(R Z7769 u40 40),(R u91 Z1381 91)⟩,⟨Z2274,(R Z6570 u40 40),Z2274,Z2274⟩,⟨Z3203,(R (R Z6989 u6 6) u54 54),Z3203,Z3203⟩⟩,⟨⟨Z898,Z4953,(R Z7431 u54 54),Z898⟩,⟨(R Z1525 u14 14),Z5715,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2574,Z6749,Z2574,Z2574⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3645,(R Z7167 u54 54),(R Z188 u72 72)⟩,⟨(R (R Z1093 u69 69) u117 117),Z5333,(R (R Z7554 u46 46) u54 54),(R (R Z1093 u69 69) u117 117)⟩,⟨(R u34 Z1832 34),(R Z6000 u40 40),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2824,(R Z6861 u40 40),Z2824,Z2824⟩⟩,⟨⟨Z583,(R (R Z4744 u8 8) u72 72),(R Z7272 u46 46),Z583⟩,⟨(R Z1222 u8 8),Z5430,Z7668,(R Z1222 u8 8)⟩,⟨Z2203,Z6246,Z2203,Z2203⟩,⟨(R u121 Z2973 121),(R Z6937 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,(R (R Z4850 u8 8) u72 72),(R Z7372 u40 40),Z752⟩,⟨(R u27 Z1398 27),Z5583,(R Z7788 u54 54),(R u27 Z1398 27)⟩,⟨(R (R Z2408 u39 39) u45 45),(R Z6622 u40 40),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3257,(R (R Z7014 u6 6) u40 40),Z3257,Z3257⟩⟩,⟨⟨Z928,Z5017,(R Z7458 u54 54),Z928⟩,⟨Z1548,Z5749,Z1548,Z1548⟩,⟨Z2641,Z6767,Z2641,Z2641⟩,⟨Z3388,Z7084,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,Z7107,(R u65 Z26 65)⟩,⟨Z990,Z5221,Z7479,Z990⟩,⟨Z1620,Z5774,Z1620,Z1620⟩,⟨Z2662,Z6793,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7201,(R u65 Z434 65)⟩,⟨Z1136,Z5369,Z7601,Z1136⟩,⟨(R u103 (R u101 Z1986 101) 103),(R Z6068 u6 6),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2891,(R Z6887 u6 6),Z2891,Z2891⟩⟩,⟨⟨Z618,(R (R Z4786 u8 8) u72 72),(R Z7299 u40 40),Z618⟩,⟨(R Z1252 u72 72),Z5469,(R Z7699 u46 46),(R Z1252 u72 72)⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨Z3074,(R Z6958 u6 6),Z3074,Z3074⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R Z4882 u8 8) u72 72),Z7398,(R (R Z801 u8 8) u14 14)⟩,⟨Z1456,Z5613,(R (R Z7815 u40 40) u54 54),Z1456⟩,⟨Z2470,(R Z6718 u6 6),Z2470,Z2470⟩,⟨Z3279,(R (R Z7034 u6 6) u54 54),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R Z7125 u54 54),Z88⟩,⟨Z1027,Z5269,Z7510,Z1027⟩,⟨Z1652,Z5828,Z1652,Z1652⟩,⟨Z2680,Z6818,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z491 78),Z3830,(R Z7224 u54 54),(R u78 Z491 78)⟩,⟨Z1161,Z5390,Z7625,Z1161⟩,⟨(R u57 Z2067 57),(R Z6096 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2909,(R Z6905 u6 6),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4807 u8 8) u72 72),(R Z7317 u54 54),(R u78 Z705 78)⟩,⟨Z1347,Z5528,(R Z7719 u46 46),Z1347⟩,⟨Z2260,Z6450,Z2260,Z2260⟩,⟨Z3158,(R (R Z6976 u6 6) u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z849 1),Z4922,Z7418,(R u1 Z849 1)⟩,⟨Z1502,Z5659,(R Z7838 u46 46),Z1502⟩,⟨(R (R Z2511 u33 33) u53 53),Z6735,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3305,Z7051,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3611,(R Z7152 u46 46),(R u65 Z130 65)⟩,⟨Z1043,Z5316,(R (R Z7540 u40 40) u46 46),Z1043⟩,⟨(R (R Z1791 u33 33) u39 39),Z5872,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2792,Z6837,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R Z7245 u54 54),(R u91 Z554 91)⟩,⟨Z1197,Z5414,(R Z7654 u46 46),Z1197⟩,⟨(R Z2167 u98 98),Z6186,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2942 121),(R (R Z6924 u6 6) u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z721 78),(R (R Z4825 u8 8) u72 72),Z7341,(R u78 Z721 78)⟩,⟨(R u91 Z1385 91),Z5550,(R (R Z7773 u40 40) u54 54),(R u91 Z1385 91)⟩,⟨(R u78 Z2371 78),Z6594,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3207,(R Z7002 u6 6),Z3207,Z3207⟩⟩,⟨⟨Z906,Z4957,(R Z7436 u40 40),Z906⟩,⟨Z1530,Z5724,Z1530,Z1530⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,⟨Z3327,Z7071,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3699,Z7172,(R Z192 u72 72)⟩,⟨Z1097,Z5338,Z7559,Z1097⟩,⟨Z1849,Z6016,Z1849,Z1849⟩,⟨(R Z2831 u39 39),Z6865,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z596,(R (R Z4748 u8 8) u72 72),Z7276,Z596⟩,⟨(R Z1226 u8 8),Z5436,Z7672,(R Z1226 u8 8)⟩,⟨Z2220,Z6298,Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z6941 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,(R (R Z4854 u8 8) u72 72),(R Z7376 u40 40),Z758⟩,⟨(R u27 Z1404 27),Z5590,(R (R Z7797 u40 40) u46 46),(R u27 Z1404 27)⟩,⟨(R u103 Z2426 103),(R Z6642 u54 54),(R u103 Z2426 103),(R u103 Z2426 103)⟩,⟨Z3262,(R Z7018 u6 6),Z3262,Z3262⟩⟩,⟨⟨Z932,Z5026,(R (R Z7462 u40 40) u46 46),Z932⟩,⟨(R u27 Z1571 27),Z5753,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,(R Z6773 u46 46),Z2646,Z2646⟩,⟨Z3415,(R Z7089 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7112 u46 46),(R u1 Z37 1)⟩,⟨Z1002,Z5234,(R Z7486 u54 54),Z1002⟩,⟨Z1628,Z5781,Z1628,Z1628⟩,⟨Z2666,(R Z6798 u40 40),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z447 65),Z3789,(R Z7207 u40 40),(R u65 Z447 65)⟩,⟨Z1140,Z5373,(R (R Z7609 u40 40) u54 54),Z1140⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6072 u6 6) u40 40),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2897,(R (R Z6893 u6 6) u40 40),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R (R Z4790 u8 8) u72 72),Z7303,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5494,(R (R Z7706 u40 40) u46 46),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨Z3099,(R (R Z6963 u6 6) u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4888 u8 8) u72 72),Z7404,(R u78 Z806 78)⟩,⟨Z1475,Z5635,(R Z7819 u46 46),Z1475⟩,⟨Z2474,(R (R Z6723 u6 6) u40 40),Z2474,Z2474⟩,⟨Z3283,Z7038,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z7138,(R u1 Z92 1)⟩,⟨Z1031,Z5274,(R Z7516 u46 46),Z1031⟩,⟨Z1656,Z5851,Z1656,Z1656⟩,⟨Z2687,(R Z6823 u46 46),Z2687,Z2687⟩⟩,⟨⟨Z501,Z3854,(R Z7230 u40 40),Z501⟩,⟨Z1176,Z5400,(R Z7630 u54 54),Z1176⟩,⟨(R u121 Z2106 121),Z6118,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6910 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4813 u8 8) u72 72),(R Z7324 u40 40),(R u78 Z709 78)⟩,⟨Z1355,Z5533,Z7723,Z1355⟩,⟨Z2265,(R Z6470 u46 46),Z2265,Z2265⟩,⟨Z3186,(R Z6980 u6 6),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z868 65),Z4939,Z7422,(R u65 Z868 65)⟩,⟨Z1509,Z5670,(R Z7846 u54 54),Z1509⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6740 u40 40),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3310,Z7055,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,Z7156,(R Z162 u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5323,(R Z7544 u40 40),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1815 u97 97),Z5962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z6850 u46 46),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z560,(R (R Z4734 u8 8) u72 72),(R Z7262 u54 54),Z560⟩,⟨Z1201,Z5420,(R Z7660 u40 40),Z1201⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨Z2946,(R Z6928 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z725,(R (R Z4832 u8 8) u72 72),(R Z7350 u54 54),Z725⟩,⟨(R u91 Z1390 91),Z5571,Z7778,(R u91 Z1390 91)⟩,⟨Z2388,(R (R Z6606 u40 40) u46 46),Z2388,Z2388⟩,⟨Z3225,(R (R Z7006 u6 6) u54 54),Z3225,Z3225⟩⟩,⟨⟨Z916,Z4979,(R Z7441 u54 54),Z916⟩,⟨(R u78 Z1536 78),Z5737,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2591 u98 98),(R Z6758 u46 46),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3353,(R Z7076 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3726,(R Z7180 u40 40),(R (R Z321 u5 5) u8 8)⟩,⟨Z1124,Z5342,Z7569,Z1124⟩,⟨Z1853,(R Z6030 u6 6),Z1853,Z1853⟩,⟨(R u103 Z2852 103),(R Z6870 u46 46),(R u103 Z2852 103),(R u103 Z2852 103)⟩⟩,⟨⟨Z605,(R (R Z4769 u8 8) u72 72),(R (R Z7280 u46 46) u54 54),Z605⟩,⟨Z1231,Z5443,(R Z7676 u46 46),Z1231⟩,⟨Z2224,(R Z6320 u40 40),Z2224,Z2224⟩,⟨(R u121 Z2981 121),(R Z6945 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z771,(R (R Z4858 u8 8) u72 72),(R Z7380 u54 54),Z771⟩,⟨(R u91 Z1424 91),Z5597,(R Z7801 u40 40),(R u91 Z1424 91)⟩,⟨Z2441,(R Z6690 u54 54),Z2441,Z2441⟩,⟨Z3266,(R (R Z7022 u6 6) u46 46),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),Z5053,(R Z7466 u40 40),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z5758,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2650,Z6779,Z2650,Z2650⟩,⟨Z3425,Z7093,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38541 ok38541)
