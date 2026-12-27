import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 8117450189224807006246) (lf 90117)) (node (lf 52231030431767) (lf 16912523350) (lf 52231030431767) (lf 52231030431767)) (node (lf 11584834534455804051498) (lf 981901279884951636) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 120960776315028) (lf 7674584206371291693076) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 1646725) (lf 3260743) (lf 8191291220809935880252) (lf 1646725)) (node (lf 6641602578041397330052) (lf 1080980469405351966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 131956696989796) (lf 106115557105825) (lf 106115557105825)) (node (lf 52232909873183) (lf 8560009908611962896406) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 59926672416781) (lf 918839888777412654) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399365) (lf 6936804511016068513804) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 8191147086930162090010) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7969822190145161576596) (lf 116557158711350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524526737) (lf 138552290164790) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644899552838074382) (lf 6936723447322287325198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811059) (lf 8117540257918819696672) (lf 811059) (lf 811059)))) (node (node (node (lf 1204359) (lf 3227943) (lf 8191201142220318539824) (lf 1204359)) (node (lf 87421577519247) (lf 16913399941) (lf 87421577519247) (lf 87421577519247)) (node (lf 173726931304492) (lf 138553767493732) (lf 173726931304492) (lf 173726931304492)) (node (lf 119311240331416) (lf 7674674278363839266836) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 11476770955) (lf 3490133) (lf 8191327250706466537534) (lf 11476770955)) (node (lf 783718705347707014) (lf 1080962878158569516) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55530505183301) (lf 855787289937690684) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376071249) (lf 7010555464011580047382) (lf 6376071249) (lf 6376071249))) (node (node (lf 5570256915) (lf 131951999639582) (lf 5570256915) (lf 5570256915)) (node (lf 103915460010125) (lf 138554572652590) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 8191291194421656813580) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164704931299370) (lf 8191345245313766752282) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 120409073901723) (lf 112163072024652) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855234388183685070992) (lf 918839889582719034) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 7674701296663068655630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104060407996) (lf 8117360116132747804708) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1351813) (lf 3326257) (lf 7674692312553558081592) (lf 1351813)) (node (lf 1318945) (lf 810734797969588254) (lf 1318945) (lf 1318945)) (node (lf 16980123837) (lf 8043735292514105196622) (lf 16980123837) (lf 16980123837)) (node (lf 120960977551514) (lf 8117423157731438084116) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 11611021453) (lf 3375457) (lf 8560289158177139441734) (lf 11611021453)) (node (lf 11879653543) (lf 1026926279700283436) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 5534689831825006821388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986931216839938277408) (lf 8117423158830949711894) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 14295670933) (lf 94564845453317) (lf 14295670933) (lf 14295670933)) (node (lf 91277957943850287122169894) (lf 7822338320538517733428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59929625468941) (lf 7231799294908138962958) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484325) (lf 6936768493214165762080) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894349) (lf 12885737477) (lf 12684894349) (lf 12684894349)) (node (lf 93091568025196665124454420) (lf 8043735281518988918842) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080978823360118984) (lf 8560289127390813863950) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335877) (lf 3473723) (lf 8560226100085774745656) (lf 335877)) (node (lf 11476983971) (lf 927847086958428190) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 1080989269122383956) (lf 106115691405487) (lf 106115691405487)) (node (lf 16980353229) (lf 7010456384819777716246) (lf 16980353229) (lf 16980353229))) (node (node (lf 113811198828687) (lf 3309929) (lf 113811198828687) (lf 113811198828687)) (node (lf 11611234467) (lf 138554572636204) (lf 11611234467) (lf 11611234467)) (node (lf 113263053914246) (lf 6051225687487578062860) (lf 113263053914246) (lf 113263053914246)) (node (lf 129757943210148) (lf 6125039693076896153626) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 5972893719) (lf 837768495797583924) (lf 5972893719) (lf 5972893719)) (node (lf 131404458745999) (lf 918836583665713206) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 6125039686479826386958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 7231979448788838760480) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121435) (lf 138552156414028) (lf 34636831121435) (lf 34636831121435)) (node (lf 31339772813353) (lf 138554572750906) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076821) (lf 6936669407425293664276) (lf 51133264076821) (lf 51133264076821)) (node (lf 3277077) (lf 7674674288259443916838) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3244321) (lf 8191291208715307974694) (lf 548871)) (node (lf 86441664369572614550798350) (lf 138553095921754) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11584834533905444192282) (lf 138552693751892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232775720983) (lf 6789149498030877360148) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1384601) (lf 3391821) (lf 8560262131081817030716) (lf 1384601)) (node (lf 8412526040113757855876) (lf 1080983767940284446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305052832) (lf 846753702403866636) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6375989279) (lf 6936714444521079078934) (lf 6375989279) (lf 6375989279))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 97318390292645) (lf 138551351427118) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 8191183108030599725068) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 7674692296060883664922) (lf 16175145161) (lf 16175145161))) (node (node (lf 10404368998033136959498) (lf 16912523318) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106114751783057) (lf 125351037157430) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609573945543) (lf 8191102044336818536462) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 6494001601647080685604) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8191237171017337569328) (lf 1335435)) (node (lf 122606218076303) (lf 6862963501421172195358) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559227) (lf 1135020369485873228) (lf 12953559227) (lf 12953559227)) (node (lf 12765570287955625001034) (lf 8560117993903508357140) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 13624270987) (lf 3473751) (lf 8117459212916736180292) (lf 13624270987)) (node (lf 1384489) (lf 954857684640120876) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 972880880249536572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376005665) (lf 7674674279463350894614) (lf 6376005665) (lf 6376005665))) (node (node (lf 84672462880915) (lf 138549069406238) (lf 84672462880915) (lf 84672462880915)) (node (lf 6936768500368374268044) (lf 131953475371060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 5903624714399380570126) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 6789140497428692369440) (lf 1958091) (lf 1958091))) (node (node (lf 10805797005) (lf 116561118134277) (lf 10805797005) (lf 10805797005)) (node (lf 3691421747) (lf 1026926280639807546) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092016033906830) (lf 8117450176030667472910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3162371) (lf 7674674287159932289060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3506485) (lf 8560136028093227171896) (lf 319495)) (node (lf 10805829777) (lf 1135006072747491358) (lf 10805829777) (lf 10805829777)) (node (lf 9298023808194401697964) (lf 138552290230350) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6241869901) (lf 8191237155624174780436) (lf 6241869901) (lf 6241869901))) (node (node (lf 1171471) (lf 3424613) (lf 8560289163674697580624) (lf 1171471)) (node (lf 12416524453) (lf 1135019267826745388) (lf 12416524453) (lf 12416524453)) (node (lf 47834058006599) (lf 8117234002149041668108) (lf 47834058006599) (lf 47834058006599)) (node (lf 811043) (lf 8191237156723686408214) (lf 811043) (lf 811043))) (node (node (lf 47832447049751) (lf 138550008184837) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015240155307) (lf 1135020367875260468) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939107644646129676) (lf 8117243010447808053262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 6936804522011184791584) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832279693) (lf 16107700359) (lf 14832279693) (lf 14832279693)) (node (lf 103366442524820) (lf 1135023666812846138) (lf 103366442524820) (lf 103366442524820)) (node (lf 1080978823360086160) (lf 6493929535256949604372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195149) (lf 8560226089090658467876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3244349) (lf 7231979464182001549372) (lf 335897)) (node (lf 88253503491431971867082756) (lf 131954281529374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565935583406) (lf 138554572963924) (lf 105565935583406) (lf 105565935583406)) (node (lf 6376087631) (lf 8559982887014198624278) (lf 6376087631) (lf 6376087631))) (node (node (lf 7600842271574581174406) (lf 3441003) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550791339) (lf 837765192095285294) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 7010483400919983849484) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 7010483408616565243930) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3825475609) (lf 954862085975212084) (lf 3825475609) (lf 3825475609)) (node (lf 8781505959783715651726) (lf 138550947823670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 7010483402019495477262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 8117423164328507850784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52229017165847) (lf 113258758193230) (lf 52229017165847) (lf 52229017165847)) (node (lf 1405154423445192728) (lf 1026932878112227404) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 102762974726248130400632900) (lf 6789122476433113088020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211543) (lf 7010609516003201613862) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 8560280133385698639910) (lf 286739)) (node (lf 105014166282395) (lf 131956697243748) (lf 105014166282395) (lf 105014166282395)) (node (lf 104466222637226) (lf 16107700310) (lf 104466222637226) (lf 104466222637226)) (node (lf 12617996333166656897046) (lf 6789194534027151147028) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 1138699) (lf 3359055) (lf 8117450202418946539582) (lf 1138699)) (node (lf 30239724199971) (lf 138549069135902) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 855766399216762902) (lf 4765294659) (lf 4765294659)) (node (lf 14967062686) (lf 6936723451720333836310) (lf 14967062686) (lf 14967062686))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1080980470479093806) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 8191201122429109239820) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 8191210137324945391642) (lf 893003) (lf 893003))) (node (node (lf 10671579275) (lf 954865384510095418) (lf 10671579275) (lf 10671579275)) (node (lf 132503030833321) (lf 131956025802806) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609573945487) (lf 6936804512115580141582) (lf 122609573945487) (lf 122609573945487)) (node (lf 1777849) (lf 7305658340891777351716) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1597603) (lf 3408175) (lf 8191327243009885143088) (lf 1597603)) (node (lf 122608365592727) (lf 783713200205316126) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100906021045) (lf 131955086245964) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765570287405265141786) (lf 7674692292762348781588) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1155085) (lf 3293529) (lf 8191327254005001420868) (lf 1155085)) (node (lf 7046766631) (lf 837764095536480300) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 972881979761164350) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241853473) (lf 7231970436092025864214) (lf 6241853473) (lf 6241853473))) (node (node (lf 10182981044251920580612) (lf 918828890909671468) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8707709974640019669132) (lf 918839889180065844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 8191020979543525720078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 7969732118148251156512) (lf 1941613) (lf 1941613))) (node (node (lf 12684845205) (lf 12885991510) (lf 12684845205) (lf 12684845205)) (node (lf 1482805) (lf 918836585410691130) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 8191246159524894654478) (lf 5436448785) (lf 5436448785)) (node (lf 3293443) (lf 7231970443788607258660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3178809) (lf 8560145035292481929272) (lf 1368199)) (node (lf 12953329817) (lf 954849988058726430) (lf 12953329817) (lf 12953329817)) (node (lf 4228341815) (lf 138554572914766) (lf 4228341815) (lf 4228341815)) (node (lf 139103053766869) (lf 8191345242015231868948) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 81604190059559036492267526) (lf 3408231) (lf 8560289170271767347292) (lf 81604190059559036492267526)) (node (lf 15637881001) (lf 1135023665873322028) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 6789077436038792790028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 8117504223624242528278) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 711652314142883974) (lf 837765192095219719) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 131403519221927) (lf 138550545399860) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 6051225688587089690638) (lf 114912724082829) (lf 114912724082829)) (node (lf 909415) (lf 8191183119025716002848) (lf 909415) (lf 909415))) (node (node (lf 990879889287708812) (lf 16913006727) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638441930791) (lf 981886980193992762) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 7231799298206673846292) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1106053) (lf 3547567) (lf 8191210156016643063868) (lf 1106053)) (node (lf 95119098552483) (lf 1080976071358775326) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015844126878) (lf 138553766740054) (lf 105015844126878) (lf 105015844126878)) (node (lf 778327) (lf 6936696430122569564182) (lf 778327) (lf 778327))) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 6862972516324592599178) (lf 131953072717870) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 8191075021639542636556) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 8191075029336124031002) (lf 1908841) (lf 1908841))) (node (node (lf 12416393367) (lf 131953476034612) (lf 12416393367) (lf 12416393367)) (node (lf 26941189365801) (lf 12885606454) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 8117288046444081840142) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 8117450185926272122912) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044242358287) (lf 1026937272199315540) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526453) (lf 954876383585796174) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726246480931749908) (lf 7969714097152671875092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326231) (lf 7969840207837843128358) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 7010609521500759752752) (lf 1204357)) (node (lf 122606352326807) (lf 16912269317) (lf 122606352326807) (lf 122606352326807)) (node (lf 104466155389082) (lf 131956026638426) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973401685) (lf 6936804515414115024916) (lf 5973401685) (lf 5973401685))) (node (node (lf 1812062219) (lf 3490127) (lf 8117504245614475083838) (lf 1812062219)) (node (lf 88859811084653856798556166) (lf 864786797509853228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 846766896543399972) (lf 13624729795) (lf 13624729795)) (node (lf 6376104025) (lf 8117315072439892623382) (lf 6376104025) (lf 6376104025))) (node (node (lf 1543675923) (lf 105563719712775) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577765) (lf 1026916379398012974) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107553867) (lf 8560145011103226118156) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 8117504225823265783834) (lf 909355) (lf 909355))) (node (node (lf 14698111123) (lf 138550948438074) (lf 14698111123) (lf 14698111123)) (node (lf 132504104607913) (lf 138553766740022) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609439662223) (lf 7010609502809062080526) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980476124) (lf 8191102056431446442020) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 303109) (lf 3211569) (lf 8560289146082511536176) (lf 303109)) (node (lf 8191210140627843104918) (lf 7822203200455068467230) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 1135032464113958988) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 8560136008302017871892) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 8191291226307494019142) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 927847087897952300) (lf 3825606697) (lf 3825606697)) (node (lf 125908377215173) (lf 7010402336126691033100) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 8117414151631694954518) (lf 729169) (lf 729169))) (node (node (lf 14295408787) (lf 94566926172204) (lf 14295408787) (lf 14295408787)) (node (lf 26941189316623) (lf 1026926280237154356) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 6493929531958414721038) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 6936723457217891975200) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832607387) (lf 119859653435482) (lf 14832607387) (lf 14832607387)) (node (lf 31339638464533) (lf 8412643141396086767674) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 8117540248023215046670) (lf 132505178595529) (lf 132505178595529)) (node (lf 3383707) (lf 8191201135623248773156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3309881) (lf 8191246182614638837816) (lf 204807)) (node (lf 2617548835) (lf 7822257243650597011486) (lf 2617548835) (lf 2617548835)) (node (lf 34638307647519) (lf 8412697198885266473044) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353243) (lf 6125012669280108625942) (lf 16980353243) (lf 16980353243))) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959791659) (lf 1135026964408254508) (lf 3959791659) (lf 3959791659)) (node (lf 927851487757353094) (lf 7674521151578461880332) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130307766132901) (lf 8191327228716233981974) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1253401) (lf 138550142418949) (lf 1253401) (lf 1253401)) (node (lf 96218744414351) (lf 1135032462503346228) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 7010456380421731205134) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 7969840204539308245024) (lf 909359) (lf 909359))) (node (node (lf 990895282853150860) (lf 131955086630988) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11437260579666835947558) (lf 1080989267377553466) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1744981) (lf 8117243013746342936596) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8191147093527231856678) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646727) (lf 3293509) (lf 7674737350748855124028) (lf 1646727)) (node (lf 125906229436579) (lf 1080977170870419486) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389089) (lf 1135032465053483098) (lf 106115691389089) (lf 106115691389089)) (node (lf 778271) (lf 7674566193072293806102) (lf 778271) (lf 778271))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350181) (lf 7822257252446690033710) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 7010510422517748121612) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 6936714446720102334490) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14563877013) (lf 102258474139655) (lf 14563877013) (lf 14563877013)) (node (lf 1369121227842846736) (lf 16913006646) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 43435743043599) (lf 6936714440123032567822) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367919390896) (lf 8191246169420499304480) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882915343) (lf 138552693268564) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 113262583398478) (lf 12953526425) (lf 12953526425)) (node (lf 119311307415701) (lf 6789140490831622602772) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 7674701309857208188966) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 8191237165519779430438) (lf 90119)) (node (lf 52231030431759) (lf 16912539734) (lf 52231030431759) (lf 52231030431759)) (node (lf 11584834534455804051482) (lf 1026937276158738516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 118761551593620) (lf 8117306064141126238228) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 1253521) (lf 3293511) (lf 8560226102284798001212) (lf 1253521)) (node (lf 8412490009117514285188) (lf 1135023664933797918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 138553766756452) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087583) (lf 6125057705276382412822) (lf 6376087583) (lf 6376087583))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 33538124849165) (lf 954868685796442158) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 7231952416195958210572) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388457) (lf 6936804518712649908250) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269787) (lf 119855693643830) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 1026937269984591926) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858300615) (lf 7305658328797149446158) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 8191327234213792120864) (lf 679987) (lf 679987)))) (node (node (node (lf 1335431) (lf 3260711) (lf 8117423173124600873008) (lf 1335431)) (node (lf 105014032031895) (lf 16913399815) (lf 105014032031895) (lf 105014032031895)) (node (lf 173726931255340) (lf 16107700326) (lf 173726931255340) (lf 173726931255340)) (node (lf 1794139) (lf 7969822183543728963604) (lf 1794139) (lf 1794139))) (node (node (lf 13624254603) (lf 3539285) (lf 8191345265104976052286) (lf 13624254603)) (node (lf 92370185240710) (lf 1135006073687015468) (lf 92370185240710) (lf 92370185240710)) (node (lf 55531042086981) (lf 882808887701962812) (lf 55531042086981) (lf 55531042086981)) (node (lf 778329) (lf 8191147084731138834454) (lf 778329) (lf 778329))) (node (node (lf 10134659219) (lf 138549068546053) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884133) (lf 918833285130797108) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 8191327223218675843084) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 8560289133987883630618) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868947) (lf 112163072041036) (lf 120409073868947) (lf 120409073868947)) (node (lf 8855301943827497320592) (lf 954868686601748538) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8781587041621250719886) (lf 8117423154432903200782) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909375) (lf 8191147092427720228900) (lf 909375) (lf 909375)))) (node (node (node (lf 1613957) (lf 3375413) (lf 7969840217733447778360) (lf 1613957)) (node (lf 2214846481) (lf 6862999530218191224862) (lf 2214846481) (lf 2214846481)) (node (lf 12685058221) (lf 1135023668155023438) (lf 12685058221) (lf 12685058221)) (node (lf 122060489179290) (lf 8191210134026410508308) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 13758505101) (lf 3490145) (lf 8117540284307098763344) (lf 13758505101)) (node (lf 12416524455) (lf 105564659826732) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 6051198665889813790732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827491) (lf 8191210135125922136086) (lf 827491) (lf 827491))) (node (node (lf 7822230218758660702340) (lf 131952939147308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122137102) (lf 918833285802065972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 7305586271203111387150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 7010555469509138186272) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832377997) (lf 16107700229) (lf 14832377997) (lf 14832377997)) (node (lf 101716973625493) (lf 8412670162993851039802) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 5903633724897170210836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 8117450188125295378468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3506491) (lf 8191345261806441168952) (lf 204817)) (node (lf 93469629776035) (lf 954868684722700318) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691405471) (lf 1135032464650829908) (lf 106115691405471) (lf 106115691405471)) (node (lf 1135028616763703500) (lf 7674539171474529533974) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550774955) (lf 810743594062610478) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 6789095450437302304780) (lf 1646665) (lf 1646665)) (node (lf 1062977070777794724) (lf 6493974574551758274586) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 2214797333) (lf 105565196288005) (lf 2214797333) (lf 2214797333)) (node (lf 7010555477762724118670) (lf 954865381221548086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 6493974567954688507918) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957436039342) (lf 7305766425083811184672) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 52229017165851) (lf 954876379760590926) (lf 52229017165851) (lf 52229017165851)) (node (lf 31339772813337) (lf 954875284074168396) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 8191048004439824875540) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293461) (lf 8117396146029278461990) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 8191327237512327004198) (lf 155659)) (node (lf 86441664369572614550765582) (lf 138553095569415) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 105016045559979) (lf 119859653066838) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106488855) (lf 6936723450620822208532) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1646745) (lf 3440973) (lf 8191345264005464424508) (lf 1646745)) (node (lf 1368103) (lf 1135026963468730398) (lf 1368103) (lf 1368103)) (node (lf 869299194036617376) (lf 846754801915494414) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610245034143) (lf 7010501420816051503126) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511147) (lf 1135019267960963118) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 7010609501709550452748) (lf 15638143177) (lf 15638143177)) (node (lf 16175145129) (lf 8191201130125690634266) (lf 16175145129) (lf 16175145129))) (node (node (lf 10404369013426501148690) (lf 16912539702) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132504104607919) (lf 16106831926) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405666967751) (lf 6936768483318561112078) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852433461) (lf 6936723459416915230756) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3440941) (lf 8191246178216592326704) (lf 1597579)) (node (lf 122608365592731) (lf 1080958479172468766) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 8043735291414593568844) (lf 139101174472891) (lf 139101174472891)) (node (lf 12765570287955625000986) (lf 7010609506107596963860) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 11476885643) (lf 3490135) (lf 8191246189211708604484) (lf 11476885643)) (node (lf 2751782949) (lf 131952938500140) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 990895278759051324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778273) (lf 8117396137233185439766) (lf 778273) (lf 778273))) (node (node (lf 1220629) (lf 94566925910060) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 138550545137716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 6789068429939049660430) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 6936714450018637217824) (lf 1958059) (lf 1958059))) (node (node (lf 12684894363) (lf 116561118535764) (lf 12684894363) (lf 12684894363)) (node (lf 3959857203) (lf 105565599350842) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 8191237152325639897102) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 8117396144929766834212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3522869) (lf 7674701319752812838968) (lf 581639)) (node (lf 12953329823) (lf 837756396002263070) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 1135026966689955918) (lf 1564735) (lf 1564735)) (node (lf 51133398294605) (lf 7969885233938512265236) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 25840603766799) (lf 3457381) (lf 8191345279398627213400) (lf 25840603766799)) (node (lf 15637749925) (lf 1135020367338389548) (lf 15637749925) (lf 15637749925)) (node (lf 56630687899719) (lf 8191020978444014092300) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 8117459187627968741398) (lf 1876069) (lf 1876069))) (node (node (lf 84022336846697872777953286) (lf 138550008913964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524510351) (lf 1080980470881746996) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 8191029986742780477454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 7010591498306157215776) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832607381) (lf 16913006597) (lf 14832607381) (lf 14832607381)) (node (lf 101167217803412) (lf 981886979388653626) (lf 101167217803412) (lf 101167217803412)) (node (lf 1080978823225868432) (lf 6789077440436839301140) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3244301) (lf 8191327236412815376420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3277117) (lf 7305766440476973973564) (lf 598041)) (node (lf 88255274378863047984037892) (lf 138551351296030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565935583390) (lf 1026940568519524438) (lf 105565935583390) (lf 105565935583390)) (node (lf 778331) (lf 6125039690877872898070) (lf 778331) (lf 778331))) (node (node (lf 7600842271574514024582) (lf 3457387) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11745452171) (lf 105564793651246) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 7231844329804901122060) (lf 7047028807) (lf 7047028807)) (node (lf 13208364209916567371846) (lf 7674566195271317061658) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 5972959257) (lf 98962892029957) (lf 5972959257) (lf 5972959257)) (node (lf 8781505959783715618958) (lf 112163071557686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 7231844330904412749838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 8191210140623480274976) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636831121423) (lf 138552290164741) (lf 34636831121423) (lf 34636831121423)) (node (lf 1405154423310975000) (lf 112163071770700) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 102762089264516544363790356) (lf 6936696429023057936404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3227927) (lf 7231970444888118886438) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 6936804530807277813808) (lf 548899)) (node (lf 122606352326811) (lf 131956696973319) (lf 122606352326811) (lf 122606352326811)) (node (lf 104466222637210) (lf 16913006678) (lf 104466222637210) (lf 104466222637210)) (node (lf 12617996333166656798742) (lf 6936768486617095995412) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 1006739467) (lf 3408207) (lf 8191237178713918963774) (lf 1006739467)) (node (lf 56628540137507) (lf 138554572521502) (lf 56628540137507) (lf 56628540137507)) (node (lf 5570650179) (lf 846761398985261082) (lf 5570650179) (lf 5570650179)) (node (lf 122610177917086) (lf 7010510428015306260502) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059277) (lf 1135023666007539758) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996995) (lf 7674701295563557027852) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 8191237158922709663770) (lf 892971) (lf 892971))) (node (node (lf 12550660251) (lf 131953878671418) (lf 12550660251) (lf 12550660251)) (node (lf 106114751766673) (lf 138553095569462) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405666967695) (lf 7674674275065304383502) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638143161) (lf 7674593222366639472676) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 8560262124484747264048) (lf 7158066364012550996100)) (node (lf 122608365592719) (lf 6862972508620426952734) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107373) (lf 138552156012620) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 7969840197942238478356) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 42334217674763) (lf 3359067) (lf 8191345268403510935620) (lf 42334217674763)) (node (lf 3288670245) (lf 1080966176693501996) (lf 3288670245) (lf 3288670245)) (node (lf 125908377182403) (lf 5534662810227242549260) (lf 125908377182403) (lf 125908377182403)) (node (lf 761937) (lf 7305757412386998288406) (lf 761937) (lf 761937))) (node (node (lf 10182981059645284720644) (lf 918828887084204039) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8707709976289488437388) (lf 954868686199095348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 5682272792713718054926) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8191093047033168429088) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832328853) (lf 119859653066757) (lf 14832328853) (lf 14832328853)) (node (lf 33538930286629) (lf 1080976073237823546) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858317001) (lf 8560181040999756775438) (lf 114912858317001) (lf 114912858317001)) (node (lf 3416479) (lf 7674692301558441803812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3211577) (lf 7674728341350577111096) (lf 1630343)) (node (lf 12953329809) (lf 131951998976030) (lf 12953329809) (lf 12953329809)) (node (lf 34638576082975) (lf 981901273039814740) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832853205) (lf 8560289130689348747284) (lf 14832853205) (lf 14832853205))) (node (node (lf 81605370651179753903570950) (lf 3424615) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8560118009301034123428) (lf 981879282807259180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 6936651388628737638412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598382910851810972958756) (lf 8191291199919214952470) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 83573018345606) (lf 105564794298414) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015240155279) (lf 1080983769416679476) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849541) (lf 6125012664882062114830) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 7010609512704666730528) (lf 7449927759) (lf 7449927759))) (node (node (lf 990895282853200020) (lf 927853682484691020) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638441930775) (lf 1080983769819332666) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839151171) (lf 7305586274501646270484) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 6936768496512700645414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187975) (lf 3178821) (lf 8560145037491505184828) (lf 1187975)) (node (lf 125905424130211) (lf 1135019266887221278) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421873) (lf 16912269398) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376054815) (lf 7010483406417541988374) (lf 6376054815) (lf 6376054815))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 1417261) (lf 138550142484526) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 6125057699778824273932) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 8560009910810986151962) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14563877015) (lf 138550545121285) (lf 14563877015) (lf 14563877015)) (node (lf 11215841098488869093392) (lf 119859653066806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784583) (lf 8191075022739054264334) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085498367919587536) (lf 8191237162221244547104) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696870935) (lf 116555078336517) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416622761) (lf 113262583267406) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 8191075026037589147668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162395) (lf 8117414160427787976742) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 7231970450385677025328) (lf 1335429)) (node (lf 105014166282383) (lf 16912523366) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 138553096405082) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 7010591491709087449108) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 5033385995) (lf 3375445) (lf 8191291221909447508030) (lf 5033385995)) (node (lf 88859811120682653817520134) (lf 1135002775152082988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 111063963566275) (lf 846767996055027750) (lf 111063963566275) (lf 111063963566275)) (node (lf 6376104017) (lf 8191102048734865047574) (lf 6376104017) (lf 6376104017))) (node (node (lf 1812111379) (lf 105563720572958) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 1135032462100693038) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521091) (lf 8117450174931155845132) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 8191291202118238208026) (lf 811083) (lf 811083))) (node (node (lf 12550627467) (lf 138550947823623) (lf 12550627467) (lf 12550627467)) (node (lf 132504104607889) (lf 16106962998) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405532684431) (lf 7674692289463813898254) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980476092) (lf 8560036937906308562980) (lf 16980476092) (lf 16980476092)))) (node (node (node (lf 565253) (lf 3244337) (lf 7010609525898806263864) (lf 565253)) (node (lf 8191210140627843104910) (lf 8043564129339985739806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 131955086377036) (lf 139101174472885) (lf 139101174472885)) (node (lf 122060556427466) (lf 7231979442191768993812) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 9887797121270329483268) (lf 3490139) (lf 8117540278809540624454) (lf 9887797121270329483268)) (node (lf 7046832169) (lf 954868685662224428) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 7674485122781442850828) (lf 125908377247941) (lf 125908377247941)) (node (lf 5973352481) (lf 8191201127926667378710) (lf 5973352481) (lf 5973352481))) (node (node (lf 117110136283283) (lf 981879285692973100) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026184060967) (lf 105565196697652) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 6789077437138304417806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 7010510433512864399392) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805747853) (lf 125357211287557) (lf 10805747853) (lf 10805747853)) (node (lf 64325255864341) (lf 927843784665448506) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595473) (lf 8191327224318187470862) (lf 132505178595473) (lf 132505178595473)) (node (lf 3178761) (lf 7674701308757696561188) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335879) (lf 3359035) (lf 7969930289725995352120) (lf 335879)) (node (lf 87650737709102135901454371) (lf 837756398955085854) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228309039) (lf 981901273845153876) (lf 4228309039) (lf 4228309039)) (node (lf 139103053717709) (lf 6493947550754970746902) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 113811198713999) (lf 3211625) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959808043) (lf 1080989266438029356) (lf 3959808043) (lf 3959808043)) (node (lf 927851487757353094) (lf 8117243009348296425484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108474179749) (lf 8191345243114743496726) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1677910037) (lf 138550143131694) (lf 1677910037) (lf 1677910037)) (node (lf 105015105904783) (lf 138550545530932) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 7674539167076483022862) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 8117414157129253093408) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 131955086163975) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947542) (lf 1135032462905999418) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 51132995624981) (lf 8191029990041315360788) (lf 51132995624981) (lf 51132995624981)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187973) (lf 3342661) (lf 7969885255928744820796) (lf 1187973)) (node (lf 99517413531813) (lf 1135020366398865438) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691323553) (lf 131956025901146) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909938767) (lf 7969714098252183502870) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 8043618181331607306286) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 8191102043237306908684) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059530792) (lf 8191093043734633545754) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12416458905) (lf 12885991478) (lf 12416458905) (lf 12416458905)) (node (lf 1369121227708629008) (lf 1026932871938015286) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232104501263) (lf 8117306060842591354894) (lf 52232104501263) (lf 52232104501263)) (node (lf 1085498367650955440) (lf 7969930276531855818784) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030431771) (lf 138552692867079) (lf 52231030431771) (lf 52231030431771)) (node (lf 864792845361676440) (lf 131955221332046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510330671253) (lf 6936714443421567451156) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 8117423167627042734118) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 8191246172719034187814) (lf 155655)) (node (lf 86440483642843358226989070) (lf 119853613268997) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11584834534455803985946) (lf 116561118281812) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 120960574849172) (lf 8191093040436098662420) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 1384593) (lf 3342663) (lf 8117540273311982485564) (lf 1384593)) (node (lf 8412526037914533249156) (lf 981871586225864734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 138554573095012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054863) (lf 6493992586751244533782) (lf 6376054863) (lf 6376054863))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238059478307651620) (lf 1026926279834501166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 7674674273965792755724) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 8191183115727181119514) (lf 15638241481) (lf 15638241481))) (node (node (lf 50031738740763) (lf 125353251864630) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 131955623100470) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609573945547) (lf 7674593210272011567118) (lf 122609573945547) (lf 122609573945547)) (node (lf 1666395640378834994) (lf 8191345248612301635616) (lf 1666395640378834994) (lf 1666395640378834994)))) (node (node (node (lf 1597575) (lf 3309863) (lf 8191210149419573297200) (lf 1597575)) (node (lf 122606218076311) (lf 16913399943) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 16913006694) (lf 106115557187765) (lf 106115557187765)) (node (lf 52233044189211) (lf 8117396136133673811988) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 10403045515) (lf 3359063) (lf 8560289153779092930622) (lf 10403045515)) (node (lf 95668787273862) (lf 837764092583657516) (lf 95668787273862) (lf 95668787273862)) (node (lf 97926090784102505085681668) (lf 891816086956720188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376071201) (lf 6936804516513626652694) (lf 6376071201) (lf 6376071201))) (node (node (lf 10403094675) (lf 138549069389854) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 954862082686631988) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8191345237617185357836) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 6125057710773940551712) (lf 1941707) (lf 1941707))) (node (node (lf 8043618172539877081226) (lf 113262583201797) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8855301943827497287824) (lf 105565599219770) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8781650092566125297806) (lf 8191210130727875624974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 778303) (lf 6936804524210208047140) (lf 778303) (lf 778303)))) (node (node (node (lf 122887) (lf 3424565) (lf 8117414170323392626744) (lf 122887)) (node (lf 1297054836638023696) (lf 864790095105261598) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091061) (lf 981897974504931406) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8560145015501272629268) (lf 1810525) (lf 1810525))) (node (node (lf 13758734477) (lf 3514795) (lf 8191327260602071187536) (lf 13758734477)) (node (lf 15637749927) (lf 131954281644076) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167501956) (lf 6936642381429482881036) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 843875) (lf 7674728322658879438870) (lf 843875) (lf 843875))) (node (node (lf 1237015) (lf 131952938418183) (lf 1237015) (lf 1237015)) (node (lf 91277957943849737030778894) (lf 1080976072835170356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 7674521152677973508110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 8117360113933724549152) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607393) (lf 16107700357) (lf 14832607393) (lf 14832607393)) (node (lf 846777897163456660) (lf 954865382429720634) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8855378520966094717072) (lf 6051207677487115059220) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326217) (lf 7969930278730879074340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3522875) (lf 8560280143281303289912) (lf 335889)) (node (lf 1351717) (lf 105563720171550) (lf 1351717) (lf 1351717)) (node (lf 106115691307167) (lf 131955623247956) (lf 106115691307167) (lf 106115691307167)) (node (lf 1826911) (lf 8117261029244364079126) (lf 1826911) (lf 1826911))) (node (node (lf 7600770206283894702214) (lf 3359083) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11611234443) (lf 6862999539014284247086) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 8191048000041778364428) (lf 4899528773) (lf 4899528773)) (node (lf 127558718357668) (lf 6789122479731647971354) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 3825410069) (lf 105565196951604) (lf 3825410069) (lf 3825410069)) (node (lf 8781505959783715651750) (lf 1026922976333217846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 6789122473134578204686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 7674701306558673305632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18144022421519) (lf 113258758062158) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511025036863824265240) (lf 112163071639628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51132995510293) (lf 6051252713483388846100) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326229) (lf 8191183122324250886182) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3359011) (lf 8560262118987189125158) (lf 286731)) (node (lf 88521357615255) (lf 138553095938138) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 125357211287638) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232641372183) (lf 7010510426915794632724) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1646761) (lf 3457357) (lf 8560289152679581302844) (lf 1646761)) (node (lf 56627600613411) (lf 1080989265498505246) (lf 56627600613411) (lf 56627600613411)) (node (lf 869298094524989600) (lf 846758100450377748) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14967062734) (lf 8191093041535610290198) (lf 14967062734) (lf 14967062734))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 927837187595681838) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 7231970430594467725324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 7674701303260138422298) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10404369013426501148682) (lf 105565599604794) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132503030849681) (lf 16912138294) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912858267791) (lf 8117360104038119899150) (lf 114912858267791) (lf 114912858267791)) (node (lf 1908953) (lf 7010510435711887654948) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1335443) (lf 3457325) (lf 8117504237917893689392) (lf 1335443)) (node (lf 105014031999119) (lf 1135001674700914718) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399665325) (lf 1080980472492359756) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765570287955624935450) (lf 7231970434992514236436) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 13624369291) (lf 3178841) (lf 8191291225207982391364) (lf 13624369291)) (node (lf 3288670247) (lf 138550008266796) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 999902478013808700) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6241853521) (lf 8191183113528157863958) (lf 6241853521) (lf 6241853521))) (node (node (lf 46732801155093) (lf 837764092583575559) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707655931444491223180) (lf 1080966177230372916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 6936642382528994508814) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 7010501426313609642016) (lf 1663147) (lf 1663147))) (node (node (lf 14832378011) (lf 116561118552148) (lf 14832378011) (lf 14832378011)) (node (lf 3959873587) (lf 131954281758778) (lf 3959873587) (lf 3959873587)) (node (lf 5436465229) (lf 8560172033800502018062) (lf 5436465229) (lf 5436465229)) (node (lf 3227907) (lf 8191183121224739258404) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3408183) (lf 8117423177522647384120) (lf 1171591)) (node (lf 106113677910169) (lf 105563719909406) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576148527) (lf 1135032464248176718) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 8191291198819703324692) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863553039) (lf 3506533) (lf 8560280160873489334360) (lf 43433863553039)) (node (lf 12416589993) (lf 954857684774584364) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 5682272791614206427148) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 8191246163922941165590) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517438318590189256710) (lf 138550008930348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015240155303) (lf 1135023666410192948) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 8559964868217642598414) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 7674674284960909033504) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832607373) (lf 16913006725) (lf 14832607373) (lf 14832607373)) (node (lf 103366241058964) (lf 102261427191866) (lf 103366241058964) (lf 103366241058964)) (node (lf 5839167571) (lf 6936651393026784149524) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 8191345250811324891172) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3309885) (lf 7674701321951836094524) (lf 598057)) (node (lf 88255274414891845003001860) (lf 7822338308443889827870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864796144299262110) (lf 131956025802838) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087583) (lf 6493974572352735019030) (lf 6376087583) (lf 6376087583))) (node (node (lf 1187857) (lf 3506539) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 918829986595913774) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 7674566187574735667212) (lf 5436416069) (lf 5436416069)) (node (lf 13208364209916567371814) (lf 7969714100451206758426) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10268893333) (lf 98962892029959) (lf 10268893333) (lf 10268893333)) (node (lf 8781505959233624260750) (lf 113262583201846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 7674566188674247294990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 8560145022098342395936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52229017165839) (lf 138552290615374) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115288703145) (lf 131955087114316) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726248130400632852) (lf 7010483405318030360596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3277079) (lf 7305757421183091310630) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 8191183127821809025072) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 138553766739973) (lf 88521357582479) (lf 88521357582479)) (node (lf 855787295844155546) (lf 1026940574693621850) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12617996332616565440534) (lf 7969786154746709934100) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 1812045835) (lf 3440975) (lf 8191246185913173721150) (lf 1812045835)) (node (lf 56628540203047) (lf 783720896786710572) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 846764697520144416) (lf 13356277955) (lf 13356277955)) (node (lf 14966964382) (lf 7305658333195195957270) (lf 14966964382) (lf 14966964382))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511141) (lf 138550142746670) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 8117423153333391573004) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 8191246166121964421146) (lf 909411) (lf 909411))) (node (node (lf 14698143899) (lf 131953878687802) (lf 14698143899) (lf 14698143899)) (node (lf 132504104607917) (lf 125351171489846) (lf 132504104607917) (lf 132504104607917)) (node (lf 113813078204559) (lf 8117396132835138928654) (lf 113813078204559) (lf 113813078204559)) (node (lf 15571026104) (lf 7969741127546529169444) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 106501) (lf 3457327) (lf 8191345257408394657840) (lf 106501)) (node (lf 7010483411371519295630) (lf 864786796570329118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 1080983771027292236) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350171) (lf 8117414150532183326740) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 8560280149878373056580) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 1135009372221947948) (lf 3825541157) (lf 3825541157)) (node (lf 117111747322053) (lf 5903597691702104670220) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241787937) (lf 7674692293861860409366) (lf 6241787937) (lf 6241787937))) (node (node (lf 10268876947) (lf 927836090164428844) (lf 10268876947) (lf 10268876947)) (node (lf 1433647) (lf 105565196566580) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 5903633721598635327502) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 6494001599448057430048) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684845197) (lf 119859653419098) (lf 12684845197) (lf 12684845197)) (node (lf 33538930286613) (lf 1135019268766269498) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595533) (lf 8117504219226196017166) (lf 132505178595533) (lf 132505178595533)) (node (lf 3482023) (lf 7969840206738331500580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 57349) (lf 3227961) (lf 8117450199120411656248) (lf 57349)) (node (lf 864779649745617040) (lf 138549068742686) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341807) (lf 131955623116884) (lf 4228341807) (lf 4228341807)) (node (lf 139103053766861) (lf 5903651740395191353366) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 81605370723245044590043142) (lf 3457383) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1400875) (lf 138550008528940) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 7010438364923710062604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 8560226081394077073430) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 86871620378758) (lf 105564794314798) (lf 86871620378758) (lf 86871620378758)) (node (lf 131404458762415) (lf 1135026964945125428) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793849485) (lf 6789095451536813932558) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 7231970441589584003104) (lf 7449927727) (lf 7449927727))) (node (node (lf 990895282853200012) (lf 1026932871938015239) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 31339772698647) (lf 1135026965347778618) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 7674521155976508391444) (lf 5839151123) (lf 5839151123)) (node (lf 3260687) (lf 7969786164642314584102) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253511) (lf 3195205) (lf 7674728343549600366652) (lf 1253511)) (node (lf 99517413499043) (lf 927828390428917790) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421857) (lf 16913399894) (lf 106115691421857) (lf 106115691421857)) (node (lf 778319) (lf 7231844335302459260950) (lf 778319) (lf 778319))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 26941055131661) (lf 864793394713935918) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 8191093036038052151308) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 6125057707475405668378) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805780629) (lf 138550545784884) (lf 10805780629) (lf 10805780629)) (node (lf 1369121227842879528) (lf 12885737526) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535523106831) (lf 8560009904213916385294) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587504) (lf 7969885240535582031904) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52228882915351) (lf 131955623501908) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622745) (lf 981897981350068302) (lf 12416622745) (lf 12416622745)) (node (lf 121510599237829) (lf 6125057704176870785044) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195163) (lf 8191201136722760400934) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 7969840213335401267248) (lf 1597573)) (node (lf 122606352326799) (lf 16912539750) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 125357211304036) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564368585) (lf 7231952420594004721684) (lf 14564368585) (lf 14564368585))) (node (node (lf 9597722763) (lf 3424597) (lf 8560226103384309628990) (lf 9597722763)) (node (lf 88859811120685952419553286) (lf 864790096044785708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 846773493613166640) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 6789194535126662774806) (lf 778333) (lf 778333))) (node (node (lf 5570207763) (lf 927828393717252126) (lf 5570207763) (lf 5570207763)) (node (lf 130304812916909) (lf 131953073111086) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521035) (lf 8191237151226128269324) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 8117540254620284813338) (lf 811051) (lf 811051))) (node (node (lf 14698111115) (lf 138550948454458) (lf 14698111115) (lf 14698111115)) (node (lf 7084346957107568115856) (lf 16912269366) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 131406606491791) (lf 8117414147233648443406) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980345020) (lf 6789194542823244169252) (lf 16980345020) (lf 16980345020)))) (node (node (node (lf 1155205) (lf 3260721) (lf 7231970454783723536440) (lf 1155205)) (node (lf 8191210140627843072142) (lf 8412499010814847860766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559213) (lf 138552156143692) (lf 12953559213) (lf 12953559213)) (node (lf 122060556427418) (lf 7674701299961603538964) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 11610988683) (lf 3539291) (lf 8191327255104513048646) (lf 11610988683)) (node (lf 7046897705) (lf 105564659695660) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 8117206980551277395980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729121) (lf 8560136009401529499670) (lf 729121) (lf 729121))) (node (node (lf 12147957909) (lf 1026915281966759980) (lf 12147957909) (lf 12147957909)) (node (lf 34637904994319) (lf 131954281709620) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140365) (lf 6936651389728249266190) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177933) (lf 8117315077937450762272) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684894357) (lf 125357211557988) (lf 12684894357) (lf 12684894357)) (node (lf 33538661720085) (lf 1135020368277913658) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 8191345238716696985614) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211529) (lf 8117423166527531106340) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598023) (lf 3391803) (lf 8117504242315940200504) (lf 598023)) (node (lf 11208532131) (lf 1080966175753977886) (lf 11208532131) (lf 11208532131)) (node (lf 4228309023) (lf 1080983771564163156) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 6789095455934860443670) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955787) (lf 3228009) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959775243) (lf 1135032461966475308) (lf 3959775243) (lf 3959775243)) (node (lf 109964519030918) (lf 8191029985643268849676) (lf 109964519030918) (lf 109964519030918)) (node (lf 130307497435301) (lf 8560280124589605617686) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214797335) (lf 138550143148078) (lf 2214797335) (lf 2214797335)) (node (lf 105015105872015) (lf 138554572701748) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 8117261024846317568014) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194319) (lf 8191201133424225517600) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022454295) (lf 138552155930629) (lf 18144022454295) (lf 18144022454295)) (node (lf 11437260579116744491030) (lf 131953878417466) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 46734814781461) (lf 8559964871516177481748) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 6936804525309719674918) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3162439) (lf 8191246184813662093372) (lf 1253509)) (node (lf 125905692598437) (lf 8412670147600688250910) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 138553095667802) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376087639) (lf 8117288050842128351254) (lf 6376087639) (lf 6376087639))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350157) (lf 8412553062806469427246) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 6936768482219049484300) (lf 14564270279) (lf 14564270279)) (node (lf 1621353596925313064) (lf 8117315074638915878938) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14563942553) (lf 12886007862) (lf 14563942553) (lf 14563942553)) (node (lf 97318524526761) (lf 131955086164022) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465414) (lf 8191093037137563779086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085497268139327664) (lf 8117504229121800667168) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 34636696838159) (lf 138552693284948) (lf 34636696838159) (lf 34636696838159)) (node (lf 1531963) (lf 138552291098702) (lf 1531963) (lf 1531963)) (node (lf 120960776315076) (lf 7010501419716539875348) (lf 120960776315076) (lf 120960776315076)) (node (lf 3408159) (lf 8191210143922015158310) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286727) (lf 3211553) (lf 8117504232420335550502) (lf 286727)) (node (lf 86441664369572614550798358) (lf 131956026155098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584825526706189451290) (lf 131955623985236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232775721031) (lf 8560027921910960783380) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1646737) (lf 3375437) (lf 8191327249606954909756) (lf 1646737)) (node (lf 8412526040113556504708) (lf 138549069004830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118368) (lf 16913399910) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6376054815) (lf 6789140491931134230550) (lf 6376054815) (lf 6376054815))) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238057828838834188) (lf 105564794044462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 8117396131735627300876) (lf 14564335817) (lf 14564335817)) (node (lf 15638241449) (lf 7010609509406131847194) (lf 15638241449) (lf 15638241449))) (node (node (lf 10404224882845061103626) (lf 16911876101) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 132503030849705) (lf 138552692867126) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858300559) (lf 8117315068041846112270) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564565) (lf 8560289137286418513952) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 3326247) (lf 8117450194722365145136) (lf 1204363)) (node (lf 105014032031887) (lf 6420241643651337650206) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 16913400000) (lf 106115557187757) (lf 106115557187757)) (node (lf 50033349713947) (lf 8191183112428646236180) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 11476787339) (lf 3424599) (lf 7674737355146901635140) (lf 11476787339)) (node (lf 95668720124038) (lf 105564659433516) (lf 95668720124038) (lf 95668720124038)) (node (lf 97926681079912863791333380) (lf 936852083230507068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778321) (lf 7010591492808599076886) (lf 778321) (lf 778321))) (node (node (lf 10403111059) (lf 138549068546055) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 1026919677798301748) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 5534689832924518449166) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 6493992592248802672672) (lf 1941675) (lf 1941675))) (node (node (lf 10805797013) (lf 113262583652430) (lf 10805797013) (lf 10805797013)) (node (lf 8855301943827363070096) (lf 981890284366020666) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125265038) (lf 7305793436785970806798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 210014103650366) (lf 7010591500505180471332) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 188423) (lf 3473717) (lf 8191201146618365050936) (lf 188423)) (node (lf 10805829785) (lf 1080962877219045406) (lf 10805829785) (lf 10805829785)) (node (lf 16980091053) (lf 131955220463694) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 8117450179329202356244) (lf 6241869909) (lf 6241869909))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 8191345275000580702288) (lf 7527046280383705464964)) (node (lf 11879653541) (lf 138551351410732) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 8117450180428713984022) (lf 811075) (lf 811075))) (node (node (lf 47830836387863) (lf 131952939163692) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524510375) (lf 1135019268363616308) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 7969669057857863204878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 8191147090228696973344) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 16107700231) (lf 12684796045) (lf 12684796045)) (node (lf 103366442524836) (lf 1080980471284400186) (lf 103366442524836) (lf 103366442524836)) (node (lf 1080978823360118928) (lf 6124994653782087483412) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178765) (lf 8191291207615796346916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3195197) (lf 8560289150480558047288) (lf 598033)) (node (lf 55528894341157) (lf 981890282486972446) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911243935) (lf 138552693014612) (lf 105015911243935) (lf 105015911243935)) (node (lf 6376087639) (lf 8191048005539336503318) (lf 6376087639) (lf 6376087639))) (node (node (lf 7600842263877932630150) (lf 3391851) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745452195) (lf 1135006073821233198) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 6936696424625011425292) (lf 5436416071) (lf 5436416071)) (node (lf 129757741613220) (lf 6936696432321592819738) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5972893717) (lf 105565196288007) (lf 5972893717) (lf 5972893717)) (node (lf 8781442908838841073806) (lf 131953878057014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 6936696425724523053070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074417) (lf 7969849211738563002400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636831121431) (lf 981897977524863054) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511025036863824265240) (lf 981896881838440524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 64327672045589) (lf 6493974571253223391252) (lf 64327672045589) (lf 64327672045589)) (node (lf 3162391) (lf 8560118003799113007142) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3522851) (lf 8191345251910836518950) (lf 548875)) (node (lf 88521357615247) (lf 125351171489797) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 12885737558) (lf 105015911211163) (lf 105015911211163)) (node (lf 12617996333166656897094) (lf 8191102047635353419796) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 7305793463174249873470) (lf 7379454317793767374980)) (node (lf 30239724216359) (lf 1135032461026951198) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 846759199962005526) (lf 1597507) (lf 1597507)) (node (lf 122610177917086) (lf 6789149499130388987926) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 103915460059301) (lf 1135020367472607278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 8117414146134136815628) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 8117423161029972967450) (lf 909421) (lf 909421))) (node (node (lf 10671579283) (lf 105565599621178) (lf 10671579283) (lf 10671579283)) (node (lf 106114751766697) (lf 1026940568519524406) (lf 106114751766697) (lf 106114751766697)) (node (lf 131406606508239) (lf 8191147080333092323342) (lf 131406606508239) (lf 131406606508239)) (node (lf 1908921) (lf 7231871364596804927524) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1597587) (lf 3506477) (lf 8191291214212866113584) (lf 1597587)) (node (lf 122606218043535) (lf 6641611579735509680158) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107381) (lf 1135023668020805708) (lf 12685107381) (lf 12685107381)) (node (lf 12765561280206010400794) (lf 7305757411287486660628) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 8117540277710028996676) (lf 7453250302387237781643)) (node (lf 3825541159) (lf 864793394579718188) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289283) (lf 1044938474623098940) (lf 117111747289283) (lf 117111747289283)) (node (lf 761945) (lf 7010609507207108591638) (lf 761945) (lf 761945))) (node (node (lf 10182836929063844724740) (lf 105564660080684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8707709976289488486540) (lf 1135009372758818868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 7010429358823966933006) (lf 14698504331) (lf 14698504331)) (node (lf 130857723052202) (lf 7674584212968361459744) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10403094669) (lf 12885606405) (lf 10403094669) (lf 10403094669)) (node (lf 3959840803) (lf 138551351525434) (lf 3959840803) (lf 3959840803)) (node (lf 5436448841) (lf 8117459183229922230286) (lf 5436448841) (lf 5436448841)) (node (lf 3260675) (lf 7010609514903689986084) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3424567) (lf 8191210153817619808312) (lf 1237127)) (node (lf 106113677910161) (lf 927828389891850270) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576148511) (lf 138552290361422) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733455565) (lf 8191327227616722354196) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 43433863667727) (lf 3359079) (lf 8560289168072744091736) (lf 43433863667727)) (node (lf 15637815465) (lf 1080980470344876076) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 5903633720499123699724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 7969930271034297679894) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 711652314142883974) (lf 95661135872007) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318524477583) (lf 981883680853770292) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301387) (lf 5903651735997144842254) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7969822190140798730272) (lf 1957999) (lf 1957999))) (node (node (lf 846764701211852940) (lf 16913006599) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 31339772796967) (lf 138550948053050) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 7010438369321756573716) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 8560280132286187012132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 8117423179721670639676) (lf 79791760605869320014184452)) (node (lf 88255274414894044227608580) (lf 8412634118803669221406) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105565935485086) (lf 138553095569494) (lf 105565935485086) (lf 105565935485086)) (node (lf 6376054863) (lf 6789122477532624715798) (lf 6376054863) (lf 6376054863))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 12550758539) (lf 1026916379263418414) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 8117288045344570212364) (lf 5973286981) (lf 5973286981)) (node (lf 13208364209366475784230) (lf 8117288053041151606810) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 10805780631) (lf 131953476018228) (lf 10805780631) (lf 10805780631)) (node (lf 1450033) (lf 116561118134326) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 7969714093854136991758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 7674728328156437577760) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030448159) (lf 138552290631758) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115288703129) (lf 138552156880972) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974708232082422267924) (lf 7674566191972782178324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293463) (lf 7674692302657953431590) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 8560118009296671146032) (lf 1138821)) (node (lf 105014166282391) (lf 138553767010404) (lf 105014166282391) (lf 105014166282391)) (node (lf 103366643761306) (lf 119859653165146) (lf 103366643761306) (lf 103366643761306)) (node (lf 1777753) (lf 8191147083631627206676) (lf 1777753) (lf 1777753))) (node (node (lf 2885787659) (lf 3457359) (lf 7969930293024530235454) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 6862972516317008347180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 855771896774901792) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 7674593214670058078230) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1204243) (lf 16912539653) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 1135026964542472238) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 8191210129628363997196) (lf 5167996939) (lf 5167996939)) (node (lf 909387) (lf 7969930273233320935450) (lf 909387) (lf 909387))) (node (node (lf 12550627475) (lf 138550947823621) (lf 12550627475) (lf 12550627475)) (node (lf 132503030833297) (lf 131956696973366) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609439694991) (lf 8191183109130111352846) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127525053) (lf 8117315080136474017828) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 172037) (lf 3178801) (lf 8560280138883256778800) (lf 172037)) (node (lf 8191075032088930599054) (lf 7527055295275178770462) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 1135026966555738188) (lf 106115557138605) (lf 106115557138605)) (node (lf 121510733373595) (lf 8191201126827155750932) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 8117504250012521594950) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 918839888643194924) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 6936615359831718608908) (lf 125907840344261) (lf 125907840344261)) (node (lf 761889) (lf 7969840199041750106134) (lf 761889) (lf 761889))) (node (node (lf 12147925139) (lf 954857687928700972) (lf 12147925139) (lf 12147925139)) (node (lf 34637904994343) (lf 981890283963367476) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458688525) (lf 6124994650483552600078) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 6789149504627947126816) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832328845) (lf 119859653066759) (lf 14832328845) (lf 14832328845)) (node (lf 64325524332597) (lf 7822347331036307374138) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858316945) (lf 8191291195521168441358) (lf 114912858316945) (lf 114912858316945)) (node (lf 3514795) (lf 8117414159328276348964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3277113) (lf 8191237175415384080440) (lf 139271)) (node (lf 1335331) (lf 864793393640194078) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 138552692883540) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 6051225692985136201750) (lf 14832853197) (lf 14832853197))) (node (node (lf 96217938927759) (lf 3506535) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485291) (lf 1080983768879808556) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 7231799293808627335180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132933) (lf 8117540252421261557782) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 86871553228934) (lf 131953073381422) (lf 86871553228934) (lf 86871553228934)) (node (lf 131403519221903) (lf 1080989266974900276) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 6936669404126758780942) (lf 121510062301381) (lf 121510062301381)) (node (lf 909391) (lf 7674692299359418548256) (lf 909391) (lf 909391))) (node (node (lf 990895282450497676) (lf 112157031759877) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 34638307581975) (lf 1026922976467779642) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 7969669061156398088212) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 8117360117232259432486) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384583) (lf 3227973) (lf 8191237177614407335996) (lf 1384583)) (node (lf 125905692565667) (lf 8043708244528061857822) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 1080989269525037146) (lf 106115691389105) (lf 106115691389105)) (node (lf 6375989279) (lf 7305631311597431685142) (lf 6375989279) (lf 6375989279))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 7527109347266800336942) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 6936723446222775697420) (lf 7047159881) (lf 7047159881)) (node (lf 13282128667113555558440) (lf 6493992588950267789338) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12416393365) (lf 138550545801268) (lf 12416393365) (lf 12416393365)) (node (lf 11215841098488869093392) (lf 16107700278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784527) (lf 6125057700878335901710) (lf 52232238784527) (lf 52232238784527)) (node (lf 8892402629997261095088) (lf 8117459193125526880288) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696870927) (lf 138552692867077) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526441) (lf 1026933977623855182) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237781) (lf 6493992585651732906004) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244315) (lf 8560136018197622521894) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 8117414165925346115632) (lf 1138823)) (node (lf 122608365609119) (lf 16913399813) (lf 122608365609119) (lf 122608365609119)) (node (lf 1423171021246464044) (lf 131956697727076) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14564368537) (lf 7305739396888977145876) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403029131) (lf 3473749) (lf 8117540274411494113342) (lf 10403029131)) (node (lf 96218610196643) (lf 7527082324569524437036) (lf 96218610196643) (lf 96218610196643)) (node (lf 46734412161093) (lf 846777891659677752) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376103969) (lf 6936768487716607623190) (lf 6376103969) (lf 6376103969))) (node (node (lf 1812127763) (lf 981871589245796382) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 138550142877742) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 8117504218126684389388) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 8191327230915257237530) (lf 614443) (lf 614443))) (node (node (lf 14698373275) (lf 112163071557637) (lf 14698373275) (lf 14698373275)) (node (lf 8855301943827497320616) (lf 16913399862) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8781650092566125297862) (lf 8191201123528620867598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104060407996) (lf 6936768495413189017636) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1220741) (lf 3309873) (lf 7305757431078695960632) (lf 1220741)) (node (lf 8191210140077751713934) (lf 1135002774212558878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 138554572898380) (lf 139101174472877) (lf 139101174472877)) (node (lf 999920078253801626) (lf 7969849205141493235732) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 13758472331) (lf 3318163) (lf 8191345269503022563398) (lf 13758472331)) (node (lf 11342766245) (lf 981890283426496556) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 8190993956846249820172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 663585) (lf 7674701301061115166742) (lf 663585) (lf 663585))) (node (node (lf 14295441557) (lf 1026915279751708679) (lf 14295441557) (lf 14295441557)) (node (lf 34637770711055) (lf 138551351476276) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 7010438366023221690382) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177901) (lf 8191102054232423186464) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832378005) (lf 125357211574372) (lf 14832378005) (lf 14832378005)) (node (lf 93091568025198314593337380) (lf 954865381355978810) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 8560280120191559106574) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 8191210142822503530532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3440955) (lf 8191291218610912624696) (lf 204805)) (node (lf 11476967587) (lf 1135009371282423838) (lf 11476967587) (lf 11476967587)) (node (lf 4228243487) (lf 1135026967092609108) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 6936669408524805292054) (lf 16980353237) (lf 16980353237))) (node (node (lf 113811198697611) (lf 3260777) (lf 113811198697611) (lf 113811198697611)) (node (lf 11745468587) (lf 138550008660012) (lf 11745468587) (lf 11745468587)) (node (lf 113263121064070) (lf 5903651734897633214476) (lf 113263121064070) (lf 113263121064070)) (node (lf 129757943210180) (lf 8560289131788860375062) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 3825410071) (lf 98964972421172) (lf 3825410071) (lf 3825410071)) (node (lf 131403384938639) (lf 105565598990390) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 8191048001141289992206) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 8560136014899087638560) (lf 16175194287) (lf 16175194287))) (node (node (lf 18144022454287) (lf 138552156397644) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 138550948184122) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 6789095454835348815892) (lf 51133264076869) (lf 51133264076869)) (node (lf 3227925) (lf 7010591501604692099110) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384581) (lf 3211591) (lf 7969930291925018607676) (lf 1384581)) (node (lf 125906229502117) (lf 954849989266931742) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 138554573013082) (lf 106115557171361) (lf 106115557171361)) (node (lf 6376087631) (lf 8191075027137100775446) (lf 6376087631) (lf 6376087631))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 59927477755949) (lf 1135009372356165678) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012103) (lf 8191147079233580695564) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 8191102050933888303130) (lf 16175145189) (lf 16175145189))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 106114751783085) (lf 138552155930678) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 6789149494732342476814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 8191291205416773091360) (lf 958547) (lf 958547))) (node (node (lf 52228882882575) (lf 119855827861590) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638710399003) (lf 116561118150740) (lf 34638710399003) (lf 34638710399003)) (node (lf 990910679573102740) (lf 7231862348601457147924) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3440927) (lf 8560145025396877279270) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p34313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181200ec67500391ece3af838b0ee9007600e875f0eea0e2c4e6401d8eae256c00e89cd072a48ca00ec0432462285c4a58a1b0e6a005c2b8807100f6039c4ad801b00fe0a843da8989010200742b8807109b60b5c3ab803d0082116c14a87b322a60be417d8cf68f6b01fc038801b0542020400e857109b61cd44ad82d7002e01ec07387570082106c4c4845b052a1ecc3da8267139a456c4ba842513311ece3ab845b052a35dc7c885790f6548ce01e80410666106c21b8975065a0b54171899908aa1e9c1d5890d21de1002469c8d312022252918c6ff0dbd48be1f883caa45b23c4465522b88ba2d7a3dfc8ff0f7e01ba51ac1eb146a115452b522982e2023a913c8ad0fcf240c3f3520582f64812890c90711ea1e123eec9050fb91f263e4912106f5489603780b524121ef23ebc83f117e1f5a911c1190299311633886751889488691086470c9230ba910cc370c9a317a90fc173029d48761bc83e910aa20ea0c6c18d0f91486e26e85a8a4331154584521788b62bfa900d20116d148561d583ad1655484e480884ea4231e2447bc90111ee1e12907c8050f9f240c3e7520d975e11445bc520b8ea216942d18665098e1e9c8b286eaa41324143e4520782fa4816088808ea4071144900c45515e547fe20e894ca3fb044c04751fb84a612328fcc0c1065d31ae3358c6aa3ef43bc426481591fe20528fac109011d47ce0bf808e917719f42e8862b11762314431891323e310148f7c7190f4d47b61cd8399011d47ae1c191e98ebe0da28f3c65f0f4147961598268a3c70b8401951e1892a17f28efc193086643a28eec1ab03723da245ec3ad030a43ec315886590ca21c445e51db8cbe1e628ecc11104a9229e48088a6a3af231444c51d5822a023a8e9c87110c9235647888d4a2b711448ad51d18ba2199c31451cf830a4736336862ca39704542e5808d074d4726214819f233d22464858890a2c31b148b051c7820e03928e2c14907b9470e26686eaa3831cec3cd51bf8b6a168a8dec51f0ac946ee282808ea373148c3278640a36f46c420b51b5900a1fce48187f2a367202c3e0c7c100dd46c63968640a35f202442ac8ff10a9216645f8858a35b174430851ab8e7a1dca8d4c75f0ef123ae4758720a34f1cfc2949184a34b1d7c1b251a3819e32fa8d0c5e12141467e174846108294676174872ea33703842d25183a306229a8cbc74b232d46661718433232f031419748b3921622ca8cac7592215464e3ae8772a323197c3ce518f886a46363a3918b8cc21e7a461c75d22611ede3db88c2a29b01bc8a683eaa313049c0ab51878c32184206cc0d907390e8e167839c873f0e8c042839ea30b1d7439751839202243a8c0c52b0a4e00ca377c6c50ddd45b628f917091cb0b1415f916c8f731ee4472872091cf1c841a088e7120e20c28bfc38b091145f645d90dd221545ee3db88baa2f303141985177920e22d28bac5250a4200ca2e3c5c7116945968b2890e911b23c44465173857a0adc7d351718e9644c28b7c5cf0c9618a28b6c7250dc145ae3a1872ea2cf1d04370485d8e8a44c23d9c6c50e42239c3d9883111a224341a286ef0af61e9a3dac6c510ba21843d987b510622344475834522ce1bba8b4c4290821459e2bc8720906720cc8b2c90111a5458e16d8340a1cb43943905161899a1bba8afc10d0749454e3d391530681457639088b911e223aa8adc3ad0801456616d83ad0811455e2e6860e86871e9c8a98342a2ab23c441a5153906a23c4488415181d603a4013808302a145460918142a29f0fa4037914d90ae1f0647787c0a297125426d514980820afc12e8284a28f1f740c6c905100d062e0c6800b0315451607b824480c3019403080950169450e0018005030d450627d858b0b8944fe01f8177011d44f627f911ea2770974141513980a6126428f84d8a26f16142e151358e861cf4386513389f213ec2b2513185c61cba897c17f0a1644a2792c2ad05663c92896c03d064a1584063511f80a2447a895c00d00020be4134512980a20b0c04751278c721cba892c2df0e96448e291872ea243241441c511f854600c426e511d89f616242e4511b80a613fc047511988fa0c6c1d35117837607041e64813920a204a680c2bf00a209741514ce399c63c0c0d48d0099c707040d58ce2a22b0d34889c05105820a9243ec90310f944461718331036e105a887c7410f3544361fb83f9011d442e22e87a6a2131424047510791ee240442f510581061882881c88f0e421edc47651018b9a186430750ff8ec216a287ec90b10b5171e3d9890c8b83170404385c6a1d71b0c3c4873521d543e605882650661439e3a48c3b888e1e6a443cc3b0f72321c6118441110d3206291864098f705040e94c3b990e30ec2208c22987722cc3ce865918f619ac87348878f361d04640874718761cc4443879c98cb0fc41e448879136221c322865f0cb2319463d87870b9e128c28a85430d7217a2873c65f21ce43e287dc185081143e632286590cc231ec61d90f78a2a18a287ac149040d43ce128827b011d43c648690ef920e2172876c3ab080143ae13386d4a1d30b8c20a50e78b9e3192872c90711cd438e232823a9213242c48450e187e2437e0a083c8a1bb1edc48950db8c9a17a286cc49909c1435e328863aa1ab19bc28884cd0af9434e0418089074d) (ReplayFast.packedGroup 6 0x49f642d88b8a4f71d1c32d8798a4ef1d1c935c6610f31499e15c914ea46f0b1c1445223859e1c3290dc5cf240b146431451e587260e3c04751798bd2227445b516f824e053a1bdc7bd107e0dea8acc4a30d9d44ae16d8408912b2254453860ea233041c07450d585ae23222d0c7290b41242e24a84dc920f1ea43d749058f3611045bb49038a2a45ba480c04d24ed23fe1c0926691fb007c90d48bd889e22f21a1c759068523ee3a990d491f31b1493548f3808e488a478c73f246d23be166920491db00e48f24151809e0542475c74b22f1238e226915891bf0acc89548dd821a4462367c6c30d9d04be01b812e8dd71b14375426b807209aa136c03904d909a601c8268895700ec25544a78076129a252c03b094912a601d84a8817300d405c40b5806a02d205bc035016d02ee01a80ba829b011c0a6414b808e052a068c04501a1034e02280d281ab011406a429980920a6214dc04905350a5e0248296826700dc09944ad807612b2137c03904dd0a76024829c826300dc09844d180961342269c04b09a5133e02584ce89af012c26b44d580961352376c6c50dd922264838888901b242c40647c392161f0a467c90b119d229648588a4802b23bc00a482391de208a40bc8ef102d1f3647787cc918b23bc46f483d91de20f23eac8ef0fa9220647788808f5b23fc3d6487791fe2372438c8ff10ed208647f88208fd723fc3f547df91fe1f7a12dc87104b5212e438884a900721c440148ab918a22aa450c8c51141223e462888e9003231440048c991e223aa422c90110892276480889c90f72404464486f90de21ea470c86f11c522164378884917f22fc470486d917e21b241fc8bf107d209645f8824903322fc40c47ab920a1eaa43ac90510e9219e48288668feb24143fa47a992061ea240ec90310391e1647e878491d323ec3c2480f91f21e12406c8f30f091c8647687208f8b23a4390425b901e096a3e1c80d04b501be3e2806e8f7b1f0c03747bb8f7a01ba3d7c7bb00dd00563d780148f631ec400a47ad8f5a00523d5c7ab002922d648a87a6880b1a0c22b818508061e0c202871f0e321e9c4868907116a18c2368c6c30da11b4e36186d28dab1b0c36a449980a6126226dc05309b549960269264a4b31cfc92c521f809e487a8e3c04d238d49362da924ca4831cf492051998e9646628f5c2df23d5454601f9150a297014c8a55189809e462289dc2bf227544f6162913ca25b043c89642a180a20a82151c05105450a9e02882a689bb014c26e44e180a6138226cc05309b1137e02984dea1b3014c86c42a580a20a92141c0410505039e02680e681d701340754153809e054a0abc04f02ad0556027815481d3013407440e3809a038a072c04d01c9031e01e80c6828700fc0a1414f809e053a140c04105010a260208288850b0104142428780820a1a25fc043097d12f602184bc8987010c26144c180861302262c043098949a60269268a48f010492352318e7248c2038c73f00e149e621484708f531ea400a527781c6029c93ac0a90e5d49ce037812f0fba1ef283fd07f1eae1ae47ac507f8d7e1af483f52719fa6404c1ea8e9ea4df00bc0138530a4db07640e9809f018d49ae3a886eca1bb1d5c2bf87a71133437444c52698212161c932526785be042408783671a020cb226dc5830933126426d526581520392931c04d00a20d9a930c73504ce0c1292fc7550f4d497636186c51905496e28885ad0afd49661cb923ea4af19d43388c48a4ab43447e686cd2165494e3ac8751163d486e015852b2435494629580dd015d493e27e8503093549363ae851f0b49492e61284cd182549267998df307723d42923c07700460a12922cda5213615d484a52439dde39f40f88d70a4831d742da8778a47f1d742dd8778a47b1d7438485b90ee548ee1f883c4a2d30ba42309168a4731b143aa9238a26f153c89b5239852a1bb291bc395066548ce0b2914e909f217c480884f07b5441e7d28e8907aa3e2a876c847105b23c441650738eba1dd250dc03f00820f32492c7f3030d232e16d90ec912f0c2c397401d803a41ca42dc8f1112d007636690688037007450d86f1008648c450b803f0082232c00d875f00e2252c4e6838b246e48cc3a887350d861e2436888c71216216c46791070dda0a2c1b282d505d226641d5841d0802115c4925237807e01041339232924b092c492522f85b6113420048cb803a286c37880432462285c361801b0ebe01c44a58735139a0e2c3a88f8f12ea1e2413386d1118e232c48588f110b6233c42386ed0516441c244848b06ca106c1ef82e9077e48544cc510788c226244cc82d9083a456a7c7c03f008248ba6fac3bf12b7232c478884691eb0ba4217841080e300f4020838305be0cb200dc03f00e2006c020807f12b60a8488389cd2466007450d87550de2010c9188a170d8600fc020878913120a541d48f8f1bea1bb446788d11216241c46388f50da21e1439985dd13be27e432e8604a46b2324480882aa20f00fc02089cd220e48ce9178974a20f010c9188a1704ce252c1ca8041007a10f41994f918e561de26bbcf650d723d9a4f6d15510c120d68838784803b00744f6875d0eea286c50089890ea219c46bb891111e220d44e6875106de1ecc1ca895b1296116c14a82d7068135de3d3845b139a1ecc4ad47b58ca6)) (q (ReplayFast.packedGroup 6 0x50de1648288a86b00b414254338faa1fe2a18c73b08621e6a3bed1ed0ef71df4391877aa3871b148e1542f829239faa16c17102a950ae041814ea8531d1419754278a2215f2a12c65b0f41508e0d08412a84306849bf541f858e0e72a0ec2bb2835505ea0b8376a83703e4a0cc373016a505e9048838a82b48b445c5413911e2332a08c2cb0511503e28284c4a81b0b64200540b897648c2a04c5230a5a12faa03c4af093543d622e90f4a80b0fc43ca540382fa50060898254a7ff04dc1e453fd8ca64bda989c74526254fee568864715b14fe6385801b011d4fde2e085cb021216a29fac3b904d11f6628f8761278115be44287d88acf1c8c39485688ac715bc39285668aab158c2aa872ea7e70bb420b53f1825e4fbe1f293ed90b21f8a9f5c4e5092204c49df84a4a7d31ba414c53e7805200c425f80c704ee1d1437053e5800602da9f1c6e9053213544428826a7c300d407d87ae8daf1b5c2ac84bea7bf4e643dd53dd8e4e1cb42b553db8a12172c9ecc76b0eca1cba9ebc3c302854ec6282873d2761169e44287f08b4316842d353d58096011c76649518f7a20fc1bb494f92a211444a753afa75e20429e9c1150b954f462af85caa79f4edc2e5534581124d12008c14b00220a5a9e6d3bf02614f2e32993c9832a18f29e3c4ff09bd4a262919288a78b1c8c394856aa787197430053c18e964c9a9dfc86f0fc94ef604680850b914eee04683a4a7731c94396832aa76f15442b0872ea76b0ad401c804702be1f029d9c58d01cd4ec636b84bea75f207414c53ad82064dda9d5c6db09814ea608c8130a74f0afc15053a58b1a137a9d1c12f001602d29d0c11b02614e7e2c484d8a73b23cc9cdc7e927331f740985397a72204ca9cac29b27272074408539190321f8a9c7c3d504b20a6a9c1c09327054e3690487d0a7171cbc18886e0a71304bc9a9814ca70f020c2e1538381a64e0c3e85385823e06240a687eb0fed4e0e90480b6a703027408180e4a6ff14a43458642a6fb0b1c142537b83ca05749b6811f0fa61fac0a651bb808646ea9bccb3f158e10745d75377813a031a9bac46901c211aa9b9ce131bf60bec66253718ba2173462f536f823e052a9b6c09901a537fe01b803b007237fa9b5c2ad05394da61ae846ea6cf05ec12a53658f7a22fc37e490b89f2242a9b1c25904d14d8618b8282a6bf0d4c083839ca6bb0d3497c5339a672196461381db267218d42148905233e194c32c8c69164231d49a88149121e229c8c3535b8de21e5296ec41725ba104a9acc2a306cd17b62e685eca6af05bc0aa5355825e4d4e3ee87e8a6a3117c9a7c7590f4d4d360f88d68a69710c43cd93498e4e105a618c5ad18614c863999320a68f1f343f0534581060e929a1c5150a91489e913861aa6830b8c99fc43308214cf60a483daa677115c5d6533983b61a4299bc6b90a854cd63a4843f0f352d5e3c58b56a2a71d648a94b5796ae2d2a999c2670f121b425abc78716ad4cc638f8408a65f109c96c532d88761e6a995c2df065d4ca616f8368a64f0b7c3975325830a101a991c267077d18ae2e7862aa643128c36a427f84fe0f3296fc42f25be4c7e2178412a39f14548e74c878ea2321a98ec29523894c6e41d885507d54c6620c81b908214c5e3a89311121e442a58ec75916394b5e23092d6a62b0dfc244517d830a22f4315871922f94c4e13f86e0a6231b1447b50d58eb64352987c1410c054c361778414a5af0ba496b530b818a1d2c16f837f065d4c2643487df025d4c1e8c48412a60b03fc8d9d1b304892e46067875b24b518465c88610a60705248c3c5cd230d4c06396832e98ab17442e78c54a5ff0eb420152fd82e6055297dc51f0d1d4be616182a4a5ef050430052f58106172a958c43325614bce76c81e51b750c8e191872ea5e305bc0a752ef8e8a1b9a976c52325a54bae0cf92e0a5d31d24973c4470f414b963b0872ea5c7103423552e18a46195c32052df882e4b76174846ea5b7029c07552d985c6104296bc42508214b5623092a6a5a71d2c062856aa5a31e2c47b5183a3061842967c429233d4b368bd862aa597050431052c9833e46da963c19f085246da94ec1dd0c212e6e39986190f0e173432684a30bd2150c446889e972322ac4744b8b858a0a82578c17707f524164828b9f257e2dda482c9051721294e8ae928a920b294c33c8b9b0d8a1d445cf8b77120a1cc43a3874916fa2aac28a844117164a7445c917b1192244c16c82d70f4e2d9c578844b254d4b16252886f00dd4b0e3a08798a5831d0c25b86dea57f110495ec6590f394aee22b83ab0f4e448448652b9a2f623a28bcc4a322f14ade05280e2a56b049c959c171029d4ac61718416a55f10bc20b48d7859a0fea30ac5190ba2234446b917723ae22ac318858103e21852956c36906d60b9c15152ab8c1e229c45b52a985621efa953c2e908214a9605280eaa5471ef4950c83f06f145663999158a2f3192c8bc8902a53f24348bb89028c9f193c25d85fca1b7128c30c85cd0f0e436a94ecb9f251624143a38b7ca5371d0436f52998f561f4294bc7470f314a5605291c6a5270294072529188821e7a947c389070a023a946c74123b54a2e324851523a14a26327863aa1ef192487b528788821e72942c5e92507228446652818e8612ec36f48fb8b5a23ea93fc10901d1) (ReplayFast.packedGroup 6 0x22be0b388aea7e30ac4a5a53e382ca4fc2340c4eb27c518563408614aabf03bcaaf551981ea5462401c687100543d634390f4a2fb1a0c8be51798f0e45e2ac7c3ad2b1d55de2749576a3fb013c8fe54bb82ca52eaa6cc0f529b1534e27894d2a97f0584a5f40b981ea02e2a49c2ab292551de39f9476a7eb058c098538381de4e0a9f4c2b127d14ce615a93f496af17645ab4b918cca4ce233bc67717211f0e36487c284b71b2412d52e78e864b9aac0c10d2b011b6e16586da8daf142436b554d89fe5532aa5c5012a95462e222918aa6ef040c9bb54dd8a0a5372ac9c2c50545531629494c4a6c70aac9b153d782ee4f5a8e1c75323854e7e27d939ea6c30b1c9b0530b887a4c2a479c15b11e5237616688dcaaf7040cabd54a5820e5292a2ec4f928b952160819484a84b1d1ca1244db89f6136a8a5c4f9229544ee020913aab231d84070836cab1f0b642288400ab1b07940f48d96ab1745d40cb8416a5cf198497351e3818a148c320856d0e5e06640ce84b123c54cae1c1932aab130924123808eab0f148c32b863eab0b11048e051f3859a47caac1c4bf0056031aac0c2c7062e0e9aabfc2c7050155f627d955caaf702749c0876101c555e61109292aaef181c2b984ceaaeb0234043831726c200a406355738dbe0a0aab8c2b10d9a55be12c826aaadb023404387612ad71d741d25569820e039ca529274aacf04242c88229252555963ae87772ac71c942d255498ec2168a36dc6db0509002601d88710f7e00242525525820e4ada75ec72b0e5a16a2758d5491d6213c475e84ef2a4955869049522aabf14fc9c1555d8b12137aaadc7230e560caaaacc025097d555e41e880aaaab05f408991baaa93552475984eb1d7a13a4a92c78d1d6d44260879524815b0b3c88440ab815a02ac3975553822a0b3c3b883a0aaa3044c2e5554f8a9a1564397554d8b161362aa5c5590dba12faaa4c49509c61372aa3c1150b854e9e12e93a6a9471254a5155458212170aaa1c75d0a3e550639e872ea3fb05bc8fe553f875a0f748fb8400aa7b1cf428f924d2a775304a9cc107120154de288854286d711048c8436386d61cac1b155358e821e82401c80321e954c62128c649007200c48a910a841354c41045533820a4a4aa98c801122554be1c591e8a3434684721552d8c82084c31d539b82324e6aa95c211043e18faa79c4ed092215cca7953a982b64ea2a94c5d90c41549e39c86e0aa4b156c06355238126548a67ec0ef19f9548e07780b6aa430c44397551f84b20a5aa8ec03b09da1f02a8dc4fd011d536604c94d8aa3307dca6c55178b3208749c054cba70249a4a655515a7da0faaa89c3b907d5533e2ab84bc8667142ca67432986521c9c199449f8126019c90487dd016e127c09854cf82fa533aa88c505098151fe27f84dca73351fc12248af8c364e64457550f825e451c122550d892a13e425e550b8ab6170aa84c17d2a0f140c310550584320552a81c095016d5406168808ea937194c32047ef82960fa442c87eea737056c9cd949aa9ff0b0c1fd54fd8e4a16a2106c20d22dd53ee04980ef01a553e637f94f78e721dd28d7c245235e0fa2a7ac4fd09b153ce30684cea9e30b2c88d40218246054a00cc0190042023a00bc017003e023aa77c22529614e8e90493a2a9db14fc05b54eb808e07748d954e98a0e044c2e154e7892e12fa468d12111a21bbaa72c507273d51f60f4947ca9c7043c2ad94dd0056125c063831127b553860b193a0a9bf0284051872ea9bb1b6c25f53ab8a0a4eaaa2cc2bf28b1536e4048244a9b315d406954d783e24db2a6ac08902a94f7e01b93dea9a7124437484d0a9a3089c95b40b9812614ec05c54cf807a042c04753778ac24ddaa66c5872997164c39754c989ca124426794c7894a21d443f53c58b42147c2cf93c50ec25232a62c68b0c75530e2ca859b0e5d53061a583570e5d4fae08d85e527d552fe305814ca97b043c2a880a3018d52ee08d83b9025d52e6041808b0b921cf42e154b780620a82a4cc2af293152d602484eb0dd21ef4412829aa96700c401684c10116050aa58c127243d52be26f84e1010e00ac0735105810e4412a56c02901c552ae155825904d94e760ad811903ea4e72a54c5c90b86529e39e856ca94b029c1a580e6a213045488454a38a02155c2fd84bca9430264068537b81e24deaa4fc3b502ca04baa4ec15b293704640a5549987a20f92a4bc7cd10d5525628393d2a9270ef49b154918fc204c2a47c103291b0274071548b808200f4198548981ee025405a54878fbe21a29d1c7dd2745521604e80e6a9071fb40a6548181de1f02a3fc8050fce052aa3ec15d029951ee45f87bca8f3140425f547787220b443ba54758a021302a39c501021e156c2e553d1821e4f42a38d14906c951be08785c2a8db1c243b9546b87061dd2a34c5090ee2519e08a85c8a8cb06740cc8032a8c71c8c3938368a8c31d1436f545f82e6054aa2ec4950981516e16182a2a2a305b48a8545984ba0a02a2bc2ed0821515637382cb0dbd514e3a58330a8a33ebc7c583d71d11513e0898115091151366888fb905f64082a25c10d022a15a2a24c73d0b7e042c2b55447833e195c8db5445820a4adaa21c76f0ed21cbaa1ed43d082d510645f87e2a87f1064a1ec72d0c8550ee886808f0e161e52a1cc5230c75))) (q (q (ReplayFast.packedGroup 6 0x16b4a9b522f875a48bab75c195046d4e2608c9388add30654b2656e7870611a25fac66b17e95b9624a84be8c6343bc8bb8630a8d71cfc3af946aadc71d742d156e18eae57b2b6fc73f0655509e2d69426aaaf555c12256dd8ca618f2998c049008e0f72318d3310c615b6e125819503a55b6640988daadaf12fc30256d58e5215b2b5bc5030c094a7e94f87a68b8f5adc33f85c6ada7052456a56d1a75a57bc29585a4ad831d84b6056cf81c211941bf876126515b3616f875f07060d92b65d1d3122a218c8bd85d10cfa1e9c38b8630ad931d841b256c78ebe0d9ab62c66b21ed5b0e12c93af04d95b060708366ad7f4b0c3cc873b183d5af639d91daad77111459e51ab8eba46aab5cc73b0f655ade3ab867f0f4d1a163ab86850f4d46868d090a2ad6b0b7c1b356b38e4a1ca43ba56b186120c6439756af824a5722b56c38b08e123a636184a311d150a61719428ad5705b40a956a9819e1a246d256a785c60e72b52d5ed12215a8e294863aad430b5caf656498eba5922ad3c73f0ee943ce39e843d072a43ccad38774ad2f1424a3750f38e7e0e543ba95b90a1210f406285bf2d2e23c4879848cab4f0e5432b80c5232e569c47882e10db5593632b964cad3f1b143aa915cad3b0b3489f569b81060e82b4cc39523315a5e1f783ed23da023c2df87788347068c20954778592556ca3b5695921e1e9ab49c08501ae4ab2b48c24b091146ae2da91aaad1f0d8c16292acad1b14242e1568b85d25a2621a819308295a1e16c95ed8a2257b2b42c2c505491c8639a8720ad070e2c9205681872a4902b3fc645258559f691a9260acf70dbc1ef848a92b7256c1e0564588ae50328d4c38b23514a76343929c8e2b115cb22940d0e2a20d2b22c4570d0e591448687a6a57b10d495e47a1888a1e82b3cc659258559de39d9670aceb43f44635673888a1e72b38c4450f35586628c9618acdf10f41ca8488acdb0e2c1b1566b8e560cbaa1cc657287159a639c86deaccf06742978642accb1cfc197521b8852486a377c7510ddd598e32b95a6acc30414072565f85820e82b2ed14906cd596e0cf92b0acb3503c26285010eed595e396852d0a5e522c019463f8a521a2c31f56558c7606e432155b382da56ca473c6c50eaa0a544735653a2f6240ab28c2950ddd59168779644a24b1d7c89245c78b8e4812b27c23d04720294073519d8ebe4672a29c75f28a5593606281d4ac970b041ce5649aa7a49029ddc0872775462e3a3918aac8f10bca2356458e3a4482b21c1952b0d57e639e85b52bf15906432862aac7f368c76081e51ed158f62da963b8a3e15a2b1cc3832c6f0b7c8cb51318b6a147c969427588860b8c89888eb04ea562ab1ac50109894d5608c815b26a958ceafe856cac6305f412a46698c8e19a2993c749264d58be28184c4a207440ca9b46e780860104373521b8326104a334c669243545e62e79178865b0974196562d8a4615aab15d3ad039d58a63af846eac4f064c237562583264c7a3c0c5cd26211c7638e87810801588e294863eac431b34253561f894654da36cc6d90e99587617484670829586e0f88dbcac331d6c4645617852e1fb641187ecac2b023415056138e8a1b8ab08c11b025d4d569aa814aac1f00dc01d85f0909322844245283a5061b52b06c275078d1b3e39a86ceac1703149ee9196a687504c9a148e98bd2228447456098d8a1d4c46453438c964d0ab03c7610a521cbab02c4c10ac534163b0859e9a07341429c8d0290670d0441986ecac0704940a156018a0612f230ac4cd0c2a470aaffc0bd03a935d67c38d7503fe3a02ad1c2e12b4557f6392872d066157ee020803d065157e628f856aabef00bc0d24d07a0ba14ec68355f58e4a1dda891c73d224518be325862eabe70224041839cabe314442a455ef821a031a771cf471dc607d473655ed8e6e2322af5c2cd073957a613a83309ceb06bc1e183289ad735ac0ff8e74abcf39ec0ff8d6eabcb3e142f08f82abc7359c73881ff1eb9578624b8530abbf35c473e81ff1f095776aee8ebb03da34f2aeec1e903ca367aac6d58d1ea239bc0ff8d64ab1b563475681ed1a75576e7728f5103ea39ba694cdc31be607fc69455d999e232d40ff8cce885b10b496c4d3983da34e2aebc2e90829574e5488a55052a28fa317c7870946574c2e785150c5d575640688c6aba7505436a55d18e461ca42b255cf8a061302ae0c1d9021a49b26cecd9d1eb6079475c55bdab7a570425e55cd892e12f2ae5c467254d57260bc8142ab7f0b1cadf55c7809e013411e55c5822a0e9aae1c365238e0db2ae0d5bd011a141414086e0ab7f041c1d355bd8dce5154140519b8ec2466aaddc2e908ce1062adcc3952b6f1cfc3bc55b5834250f2ad9c123029d56c6a1695af82aa05b41e455ad8a4618faad5d5a928ca18f2ad4c52d0c75569e29180c52b4b1d2c2b655a384ea098aad0c46f08d2567e0c992b0ab3b43bc204559b8e7e0b8c19555998ebe0b7c1c1873f06ca4524195545385be1cfc39748c38e7e14a446142098eb21a2406782090f4d4df63a5945326fa0cbaacac41d2b29565e0ca8642a81b0eac20e940cab2b0eac16c840110c2217c41688450f12099c93083bf06de53ae1ef848491a31b1446854e382ba53aa9e7c10f279d4fe638493f8a4171b1490554b58a0e538a24fc163093d) (ReplayFast.packedGroup 6 0x5f0e10a8254af83088495b57bf80920ac43dd43e787ce5cfc1345273823249cabdec30326c55eee15783d5052d555e0b480fd2aae0dcabdcc04d00a20db2bdbc0f101a25ed63e7880504895ece2468485049611c2bd8c08b011a0feabd7c22b06d95eb616695c4af5708ac20b57a984364d9abd3d3332cea5032bd2c07f00f60e72bd1c08501120952bccc16f2f315e860e585fc886f10dc246579f82225e62bcec1ad082d5e6e1638282af33085c12a43bf87561e2416c826724c243b41df57978a161c32bcac3b507723edabc9c3a907b15e4628385c8af1f5e3c35f86bd21855e3e7c086b91ef95e36393872b0ee95e2e07b978982c60912bc3c1112bd547d628391f4aac71c8cab157858e121c2c04754fd8e4653f2bc1d0c71b7a15d485f51bf8eba014c026851f237d466e3ae87250b0a1dca06cd19b01b15e0627e85070b3d5dfe7c386e91ef153c602094f0aefb13f4a2f802f09b131b6338866b18d94a6694c80d2aef7530448057798c6a1a42104c45f041126ae4d589ad011d5dde27d91410b8a160c397577587aa0a6aa8dc0532a355dce28f855b092a168abb8c429288d5bbe32696eeaedf1e1c32688e8aedb088ca58521d85724872182c90d21de243c4228911105a48b439a82d9075610743c482672666456c18283bf2e9e0f0436a84f1057648cab65c65d03b10d063aa8340ad17119cb4554eb859a0e822c0c519240a49f42c0530d81c64adc98651ef83be369233ec2c7074118c633e85d12d9618c4204890d23dd48be22683ad22c648bc1ec836f083653aabb5c6870f4d4b46a0689eda1e21a122a5c5cf25a115162a587110a891c8636182d90e410d06226922f052a27b41a0576985960a0abb3c2ed083136460ef8d90aecb37340f28d2c9d170bec74557638a422f12bb0cd9103ca3a92bafc4b10ad945863a99160a3bf118c8ef575d832a1902badc193255d192e361864aadf7147cb7d539585660dcc41d88150f7e001c1344bbf84b24e549b14bb7976e48145df56338e9658caba6c6c32e99440e291873d22054cae39f932aaeb3097c17857578a9e1dcaaa3c7732a8e1dd2b25c107069e592aa99c20f2a655d5622a845b16bd5d4e22a8a3eaea31d742cf574f860e03e4182574d8e6a4352588c75916215d2e8d595f9248244c408683a2ae93428c0f58dbca66f297c96b8a3e8bdb18642f6471f8cda4cda17bc71f05ed192e25187330c9a192aba3c08701160952ba2c64d179b17345e65743832a4b82ba0c73f2ab61de200ec01d1f5d440e32b8564979b18642f4464b8b5a440a2f8c5150c96173c39984a30d86296c4819179117222dc916888d119222748ac85490a861d442f882b709ea03ec0b38bcca687128c9a19320ae7f205c42b4835875a20d48ad4bd7884a2f5ab9ec5cd0c3218461d681490c21543e0b1950ea8f71d7c89154238a52190a935c76d0e5d2f7e02580490ddd2f5e231942297a3069c2464925924a1f6a5e2c73d23392ec6af991d88aff15fc5ef4bab872a230637f877a85ef0bdc2a4457f8afe23043cc457f8cc219642bf4b9b8b5a14445cd457f976219142bf926b178a2f4499b8bd7221e11045d55337920622e4446851509461ccc99b9178979b51ec37d4a5b92065054990457f8afe296c3398bccae7713f426e50d78ca618f486b81b10e4a479ab9cc4af2cc55cde2c7872eae6b0e54b325501887a5662948c5fd037e180a935cbab06d62f7a8fcc73f23f146b69a393a897bb009c0a74bbb827e17fa558c5092a0115fe5ef8ab10afe2f445d58659252115fe5588bdf179a2eec2bf86192e692eee322879895632f7c460c73b17b915fe2bf8bb124d62f7a2bfcbdd179a4a2c45988c122f6244c45b88a71172216c28a86670c462ac43a7875d17761a343d385ad0afe46b422586c101920514120823c95632f3494588b9111a14545ef879b2e6e5ce45eb86ff246253e48b3849d062a150c39b8ab0ae7314545e68bdf17365cd2b9bcbcd17be199c2d587730dfe2f5c8bc9735a3b62f12b99c5ad0cde15c429985d90c32193486590c72e634414b7e572f832a4dfab96c19523715cae1b78778ae5314049fb572787521e2c890572582fa023c27e85070b415c8e2cf85a301c21a42b90c2c104c20d1c15040118fd62084008556b81260342a9cc1072a7255ac074571f8e761e62b8ec6bd21415c6e1338fbeae33147c2da8564a5734a2c2e892b8ae2f050c0e756278e960b8c21988eb018a12ec13b958b0ad94d069a0962725615c5621790dea5cb0ba497252058ba219ec9025713893a04ac3025711888a4642b87c11927bd5c3628a88c8ae17197ca9a5477872251dab61c2ab2d8558862789620aa330264a8c52ed8cae4bb2990c7872641486e231921aac7b1cf4b1e51598f0e4562999c73526654cb639d932cae1310d40cf8416ae0f10f41bf848ca2ff092c8bf427f8886050413f45478a2a19242a34df58e6a4ccc1338df4ae0b1cf43ba52e98cbe4ba2b27d64f020e08f2b77c7332ddd5c0e246839524d94c5621e9314ae03054c01380e6adff0aa414c517f88ca45fab7ec5070b8543ce1ca90f2adf716d42cf4b3596a22cd4b7cc44123195bde13082a6adeb0b1c24656f3869a592ab78c43b0f39113e22784088dcf1d0437350f3a32e1cac87956ef894654dab76c0e121fd440e2889102aa6f)) (q (ReplayFast.packedGroup 6 0x271439d86e7137a24c4497803f12a60b5cbd287590d12128c32589a70eba1dd437886cf119a2284ba289b0926310ec4e2892b888e470221dc441238210ec99a8942887724acac286e714220dac4fa84a30882463403d80410086020421d928712de172c32c82671f82281c3538a5a925711048c691c113b1247ebab9546887f10f447844318752484200dc73d003500fe218803f2bf64b5201fc03f133210c422091c1132500fe01f8989007e10c421f892b007e10c421d96f9250e196449b898512be25fc4c1826700e319ac52d403f923e01c401f894b2382250a01fc93712621e1c361898d007e010416c893512ea1074133883512ca17746fd4935931a24dc02080430f3647043a3896f13b2107413384a31f6124c650b86e723822842038c431083601c44988441142d24c620d958f10be0eb449b86c30f0e23dc2e6897b140101c6228891f086224dc01e8043129624f44a196b900e21bc43228939118e4564498963d0cfe24d449d85cf0b8d2636218803f008248ea4bdc441086124f64a586e7127924e649b87870d860eb487e880d2b1e173449c4965929625d4ac7967521d5247e48f84308d131e1c4de86e7139901c6038971f129510c64e68689139a10c493b89a088632594218897a92cb273420d879b0e762712218c431131a0b6449b89cd0dce26f43c386c3106a17344d84431926e273437389bd09460104021843112ca099c21a8fb08be31e1c2f84937926e27c44c8965e93e327344c8c93706d63e3c3da89751442006c39e898193120ea44c089de8f6b00fc02187b49303280450b8a090d861e2495c4937926e27e24b4c4610852122249bc07d00f601fc04089ab13ea1cec3cd8071126e59f44f88981265a5ae421589690de2264422897a6887700fc020843aacfb1b9c4fc565fad7a271250bc043142e48c4510564b808e5c3a344c689125d19fe3a3803d0086148c32a856c887f10fc33f55fb886a10a44e6548b807e010ca45443b887648ea908c6c32421523617e8fa2a9171944302542f83f207c473f54199ae607d469a53d58a76548a794cf29077a3d229a6cee9269a39ca9cac673285d286e0cf81ce923f10f448f4a1387a6375a218c4311435276e2669156930b2614373898893ab024c07797d32ad518be39982670c5d2516999841d2cf924fe25190ea923f0dfcafd4689888e19fe16f874929151266028804d0e5a1ca41b6405d80ba1a0c34489e680bb247433f891e80ab50d40a140038092011474d8d4b0932000c02a8cdd272a017439e874322763a344998ea305f62512499c1072cbd017624c93d500ba1ce4bfe893f1da6012474d93950932017439c913b1d1a015466e853b1266275417d86cd1d461db476f493f80923a6c9ca849900ba1ce489d8e8d00aa33749ea84fb0ede1dacb728ea31dbe3b2417d86cd127d01760228d4b27aa0174769892d82125fe202ec05519ba4f544ed805d125a4e5402a8cdd09324f544a289db0a7614f47648edb092a12f436e85f51d1a3b6418186bb1d76071473f492da72a015466e80491d364f5489d892d1d1a3b7c50989db0d9a0174b728ec8a72b015466e849927aa1d2c39f939500ba276a9cac4990e8a1cfc3a580451a964f54b728ec9272a3b4c08497f6a72b126439f874b00aa337429d89da80ab12640248e9b27aa01543a583250e7e1d14746892d1dbe5ffc509492d858a13fc3864055a72a3aec9ea80451a96000ca42858d1da6040ca4684990e4e1c8c0248e9b275a155476d86b51cfe086c107824b1d86399c20a964b07fe3a8c02a892ca72b4f540228d4b000652142c6980080bb13ec27c8ed30a763b2202ac499008a352c0248e9b05e60be417e8e8d19ba44ec3a193ac800701146a580491d360d74761834f1d460cd402a80050006015c02c805d00b63404746941905e6600c75d832906e64e5441b83bd0fe6376c0d781bb1cce39fc0f083ff030d600ea0c8499064e337417980451a96012474d834f1d460cd4001805b283550660248e9b1a023a340228d4b069e3a8c24c941905f60be466e8ebb26ee60060e681c11da63b6c35a8e7ea83325140248e9b1a023a340228d4b069e3a8c19a84990e4a000c02b805b28a61cf49d68cdd05f65062bffc6cd2ffb3b24bfdc4f92dc9530e1bc883b10ee1bea24cc0451a96012474d93d52986021cbfd835906be036c24c872eaff7530c0428049054a3a6ab0ac2fb1d19530e9ea80491d365fec0228d4b2c2a5bdca61561581ce00ac014961509b15fee0228d4b00923a6c9ea835906be530c39790d927a95fe627d97f78b1a1712a40c035008a5202a5dd33927234e44a5d54a183ee5282bfac45715e95fce07a951ca73307740ae9398afe311ec8ec57ef80ce0194bf6c8bf0df15fae1d68630afd308b41a980e2ac2f585c0a557e7a68e540abe3c1072f8d5f9600593deafc7063405d51bb85a246eabf0c2330b3d5f7e04e80a503ad5f7615382d2afb70b4489f57d98b1a452abebc2ad05fa0ce4a0d538982b64e229f1c11907aa4f8a959c21725655c3e0ad970eafab18943069384841b05bc10657d3a71a02d2be8cc37176a06145395561aac2201abe7cc670c8e31f2010c16d00415eee0af83d52f765f361f488239046215abe5c2fb2f93025407c80b49013202442a951382ca0ad4a8957c786a65342be2c53d0175) (q (ReplayFast.packedGroup 6 0xdc3cf83c1075610d42bf479f8a92191450c8847245a1e7c424d2c3141d1e7e50c803b21d6111c4a04549943200e401d803713e215fc664896b075615244eb8849141e1e243cf89f325d250944a0841b12b643aa3cfccc912d621245078789143215244eb86610e8e27c42bf83ab007200dc2e7960f1146212c1e0841b0f3d212650c854913ae19844f8857f199225ac1d58039006e54d420d888b097627cc2e7878b2c1e21241e0488b806a00ec01b8d1b038e391a2a4c9f10afe33244b583ab143200d401d851518761524445887b113a21149739343141e1d048f3878b23b627ca8f3ca19007200dcb0783c113e6106c8f35343807200ec3c486d4a5cf00d401d851518761524445884510f627c42bf8cc912d60eac50c8039006e1dfc2e786d5078227cc507841b2e1530ee50c87310e6e30ec4a04cc9943211149a149f1a73228649d992e905c610d401a803b006e27c44eb80c50cc24b9c6648d1b29664df24f8ca1927664ba44f98435006a00e44f8910f141d4ece50c8435006a00ec4a0939912d64ecc4f985cf0f16583c44f888d231a275c28a87370a914ece50c80350076197c8f394252a6a1cc44eb8a0f0a2a1524a0990eaa733286421a93439432462c4eb80350072443cb888a0f13e227ca876c3c121da0c1a991c89d108a583c3c183c0a63b00d401d95f0a51f047c0f981868bb704742ed8130a4fb0f549aa527b82e2085c0aa526da9260ef440b87e1074d498e23d941e89b30a94153808d006213628fac4cd0ea619ec28c85d1112a15f200dc01b23e9497e00d9784a477006cac452298036546a3bec01b0ef9481e00d9724a3fb006cb1351f380365c0a879c01b21e509d600d8274a3db006cae051e5803656aa8f1c01b23f9475600d958aa3a3006c8f951818036478a8bac01b28c902b600d80aca2cb006ca1d516180364a3a8aec01b24d9456600d91e4a25f006c90348ef803623ba894c01b23d9446e00d9180a21b006c8ba50d3803644a27d8c01b225d3e3e00d911a8067006c019408f8036023a73ac01b221937d60d38df499b714ec66d4df59bea084473a8105022258a4235846f081e10341e68ec59a020d9a73ac2111bea06ac9b383c89beb11d40d38c649b1b00c4a3f4cef852a45848b2868499af1b0c3c483a9224132f600d850723a92efe0af814a956319ccb9e4a6188b24c72510c11f2731285e15797ba8b0319ec2c04a118e66587a17bc71305ed1c7e323871e94130114bf94a0788be5fd24a2c2d912890efe20e83be940311ecbcf49f9820a5ea24fac2ab177d18563a9861493e31ccc9a143a782b60e9a4efc11b293d25960bd8964926f042449b408189fa02024ecc1072fd124ce1a78932939b0aaca8f49c589065e1a4dec0ef2ad5000e0238002841f083ca2249b582ee05e43ca4427872a109cacd48e98f0e23a24d8c75d2a7926ae3c48df4932b117cb5449718e4a595a4abc4431ce9251e284955c8d030ac434049218036142c1679206874f046409740a1821e57bca5e83a70142510a267c1ff02b6046430684cf29051e8633c867514c10176026805300ba168433289930d2214a42d195490e561d744908957110e117c92f890d21de28943cf97090f42111c4ca8971281a251a490c053009a14a42d1875d1241269e0ef8d4893430ce46df49938e461c942d140cfa3520e2c393926280bb268433c805d134e27bc4e88a250eae26ac8d4895d019e4d44488885b24b6264c4f049ab80ba1c9434a863a934f5c7c94389c8934324a4b8f8920933307ac0fe8e7893271a54a1c499199de3df429d8f70931b067c320498999ae14f4762498383d6079c6a5491d8d5a3dfa02ec07300ea247412a869300ba014c94389ef13061acc50e90b9099a280a48ec69300ba26344c4891c931b01340278985218e1afcaef49899306261635b86b31efd260e029804d2f052606481941522b125fe945927d11f525eea60953892eb46ac92082cf0e7a1d7428f95f9021a45b48ce839c92df049ca1592b692cb120c8ec495f8eae19d42e885190b8e183c356857c92a70bf4be4494ba4d203a407285c90b86029c3af95409287006c5584881820e4adc072851f298105360ee814c9013059440491448fab1dbc3a644cf8faa2204069800f099d24f624884e509511ef601a80fb0f7924ee16483c3286a4f5a49cc03501de1eba49bc58d01c924d62fc81792a0d24c626d944291a71bac469857c925f006c056877121a51ed619e83391ff51b9e6c68d87066e368a367c10927651a2627784a48cff03cc07c8cbc8be705840a645eb8be61dfc2f5464b85d20d9221fc329065e097c142443b8e721bfc37043418036013c9144081a8be00bc26e407fa132345429d909080fb51d42b6407b88ee0f22021c477074901061d592b8807f0b6c1a0403d8f124c8a00dc03f139a006c01e8f8f12ea1ed44c0403d807e285c01f801b13be27e401e894b139a1e1c2518f8f12ea43ac46688a12e8a280201ec03f008228844e6803d087d006e01f801b144100fe01f807d00f600f4021807f01021b9c21d8953138a26f43ac86c3126224bc16b87350c96268493d867f2c7a26ac4da89a70a324574334464b8dce10ec4de8931125e1cd401f895305ae1b0c4e2873b0eb201f403d807f01021e64322864b1356522c4da89b10a2a45748e8464b8876) (ReplayFast.packedGroup 6 0x515cbd94c2da8b20a241c2836496fb4afcac28c3516fa18a41b58c2ca7331aac3518f6692db2f7c4b6534f823604647304d4389da0ad40b283eb10ae547450493b50096350a53ac6790cea19c453a4c458cd631129a5cf6d0d9a3d8271dce450d9a38ea991c5f52c5d4c767a58f2d077237b297ac02b00620bc26bbcd770d7a1afc84b4a778cea19ac33c8a76a5cf061477892cd9cce07946af52c1811a022431052878eae1e9a942c90f129148d636684f126c947c612c8a16a3cf0d6c934872ea32711542288a94a30739d42454add884e45ecb62424f849a093c92f4adb9f5e40ec1dc8e2a95832b6c560958515b945f632c971ea1f7020c1fd442b885631949a581b32de133be14183ed2de9332614183c698c31d54b284c3b9c6e0ee47dc4c05a10239341de8fc697f3118cb4445438b9e1454251932114b62fe446686a1111e150a5fcc4a3250a4c825c2c43d039d004e37486fb11b221f440e84d100260a6a59dc08b25e92c762dd838d01b62c464c98778960f08ec11f824702a52b9621c8c6495030eac9084a218ce219ac6374a19ad6e180250ac4352a69283e17c83b3153928163a88b1c93e7114422d8ae493e303dc51049eb859a0b2419449dd8232527a4ebc55b0979272e01a80f90f81270e07d950293835d54575845115e926ee08f81f1031126be0cf943e9353109c33592cc934b109c3359652933f0f7c01e49978f9e2362008c2ad00221f4c068800b001a585a4b9c2192b6525a610f97f092bf047c304814c92b315dc06a491784724dd411b489f88aa4d3a390c485058e0f1a38dc4271156475c266895e8e2f0ba423083688c53109c8bd866b0c8e173c31487170e361e9cb93890c884f19ac4898949084e221a38ec4fb0b1a5512213c917113e1c8438e866b122625244668b1f0afe3094174875f08c20e2c96b836529f22d6c8a48c83084e2b7c99982670de23ef4b8286491879245e3358913269d227e3358913269e1c8433589131292218c58f8b9d075a1e9c38c8c2521f6245c2004721ae3e1c7644f87210e3a19ac48989490cbe3012459c89f0e3a1c848e0865f180d1c8644f871d0cd6244cac28721088222ca45ecd1706063efa459c36b178e1e9c96a8b108e43227cac293350e3a218c220879b221e1d1c459836b185a2b3c630851505b210743908b4b16220fc44c38a8121f60eb45c248b3913e561438e8863266a0dac567958f1709227e33589131292218c443889f0f4e1c6461292531166174463948b38716191445989690afe22f48ad89179522106c8bf48b38c8a071412581ad1522467c8be857e913f19ac489894917391c764b9871d116619ac4898949132e245c4ac8185113e45fc548489fa4a6227a4acc66b1226252438e8973132e245c45981830afe467c9298958932f25cc38e91c092e7244c4b9498788ca092c243471d92261c744b9c66b12c72524443479788825aea38ec71d0bb219ac489894910c6188c4b189730f2e261c2208447088a2ceca068ac2930f198c39e85b5235230923cbc75d0c461e5c33185b5184a56e421c89868f2f106c3cb967108822c1c4658b3a92e719ac4b9471d8cd6244c4a4886312c61c742208439087a25cc4c3cadf281a2d6a38ec66b122625244b1841b10c615fc6128bf90e3a198422386690eae2fac56196871171258e489866b129210d44cb48b38cd6244c4a488b312c625cc4c38997885230924c3c9630cd622cc21a897292ff1d742da91ab24820b3c389839c92e7244c4b5c9490afd258e3358913129222cc2bf85d90c4625643ab88872382198c9298c4f05d2550a4acc66b0f4d25263a887a6916719ac2ec891310c6188c8f8841b11661d643a88757110e245c8e08b1f0cc65a0c6274917a3823092459c66b113f244c3d3488ba9be031a417c19124a11ece28485ca8e27147ca2581071216168a09dc4b3027600ca388c11528d24b042e4470f818a57f496946d58a42126a369c25304a2497a32dc5ef087a10e42148441083600d401c803b006e245c4cb897312920b641d5865b060e20ac417887b108a223c9a183c1142a1e2c4fb896b13ba4c7450f854513d61bfc39c85ab2325196e20d87130e621c3c39a8737142a287c4ee865b281646ac3d9898713ee27ac4ac878b111619d422d96948cb700d401c803b0de21bfc50a87350da648d418346518dfe1dca2f7c549135e17bc32d86450ca2272a32dc9bb0072196c4cf89c313965c7c39d86d52642476c4d446d5933e231c459928b0cb226ca32dc65b252e272a32dc9cb007200ec01b86550cb626cc4d486670ba218643c385eb113e226c91688b30daa1c4431445ef939659fc2f78651ae3e270a2f7c5ef13521d0401a803b0ca2196c4d9899f0ba25b144bf88b9134a22342a289c30b561bfc8c945ef8ce21d0401a803b0c3217342f7889f11362234452910113861334b8f86ff134a19143ae8773235616ac2a2899e8bdf00ec01b85eb0bde19143c59535088a258a4b5c035007600dc94084bb0cba1c1c3828d1b1c8e030c09f808e92b7043c2e249418a021712451c2c907f5222e01c803726451e7e343814923061e7a425c10d0741210647088409093116c677479f8d0e442a2a4c549140a286432c9287138115262a4864514321e7450c879f088a25aa3cfc5490c8a28643cf878910911e7e20d8a190072))))) (q (q (q (ReplayFast.packedGroup 6 0x77ca174ab381125a6a555cfbd209a0ee47204aa98ec25c8a54fc145248607740f28d5c952b3dbc29f8cec951b58547514a859f8e0ee482f4a7d8d7e393252ccf051bc60ee477d49f3a1e2563a459c68d188a426a431cf170d7e3bb2126c24d0301213e083808e8f371e6c7a786b91e991e6e35f86bd20b51cc66658d09077233d21b5c44106d519b61d6884f25fd18be2b886750d2649122e3c4510c51150e33681852c824c92215c051058a023a1b5d2bf221e0dac215958518ed10ae215836b14b227cc2e3862f0f361c9cac2878904ce464439884170a851cc6133940d10c248b49908c5c8a871e743228bc109464c8446688a1179a2f2a215c36b266a561456b436b8b8e1e6c3938417116610ac3cd87310f3a443c8c69585266a218c1b586450a862f1a431c36b0c5e29644f99585281a218c8bd8c552d8922ce31789f30cd64cd4ac2836b0f3a22cc4818ace94b310ac546836b13e610ac3179585134a2d2a4f9c62f231a2df4215918d2b0a2d124d4c28928220fdc3ca45c793e6171c0c1842b0c5e1e74322918d0cd6109c4d4917b0ba218b428a8b4293e72a542e3c42b221e4cd44f985c714b20fdc1444a5993e610ac887879d266a06b42e39237091922f614483f72de9171e3ce8a8503664cd40db81830c5e56142e38fb91c6e0ee445e90468b8f1e7454285c70366443c8c69323266a06dc0c1862f2b0a296470283b51f5a22f645e8a7d15ad29661d983bd1c4e332c724879314b2394a542c5c70f3a06b43c88a6d8d2208ac24345c786d618bc99a85c7150a2a54887958514da1a441158ad718ee56545e94a9784561a42536c79b0e4e1e74ac28bf914d92a562158a8dab0a2d4a53ec79d0c8a29f428a862d22f618bc2134a858f3a171c33281830c5e191454285150c5a2a268bd842692d750344b54a85885618bc3ce8645231a2df45a08a7f8b9e26a2459d17b116529f6215862f231a4cd45be8a9e94db2e4454445c78b8e060c8c88a6c94df19ac3388ad294db18bc3ce86452b0a4cd456b89a90ba2173c5664a37820e1222517c66b0ce22d3a2e3c62f0b8e443c215933507ee0a243ce81b7117a27ceac28c6c917b261c23b88bd20e1261ea26877f8efe0be41818cfe8eff523467a46d18d7e1af4862436d8e4e1c8c1b3847706d9171e215879b0e4a1c8c887918d0f3a561499a8795282246440d981ad281e121c24691152f8e488c51e84ff0a120cd44c3972323121a446228a2f0d7e35cc6f98f331ee63d4492480f51a8510ae1b583f1078e0fc49ff92bf0f3a443c3cd9585266a44ec1e4813d037e123467782c70046095c215879528be32f43108a37147a0cd44c386910b8e1afc4f945c79cfe3cfc50b8f5088570fc43ce9335221e0f240df848d027a33bc01180ad0de200c416384870366099495f842b27fe18bc3cd87310e4a1c8c322918d2b0a5aaca3f870d147a261cb9183530d223114368877f18ee173c2e392e7134a29ba2e3c5c717711dfe62c8bc325ce29f2368cc450d222a143688c5b14fe4b9c2bf46d192922444486922d10b645dc368877f14da310461588fb18a529b65db92e721ee29b2542ca85118e24244b14a858f0e1b4252ecb2d08a22ca252cc30314a31b345604a3d810e02341d04a2b81c2518a4f9d05f1da6285c804462f88961e6c3938723221e1e7499a862f186a0fc424381bf079118be3cd87272b0a28ac5fc8a3d16ce28f499a9585221e112c3ce89f30c5e0f7c515824b09120dbc5cb8b29077e2aaa51ed3352b0a443c3cd844b0f3a46444f9862f07be1c9c5158bf9049612241b78a3d08a21e6c3938bf9257e1e743988645221e4634ac293350a872f645e98b5715662cb45d982670a8528f651e8451178d28f65b18b8315520efc5924a2b8f4a1e7495f91910f361c9c887918d2b0a4cd45158a3b88ba2412515ca89151a29c422589f314562944228841114b128ae52d8a2b04ce291a51cc6790ce219ac5424a378cca1c943919781188928be804905f1f8e47c4769462f8c5e1e742258487035a4b3c4c39585144f2414228845d14b91c7e39387232f7118be99a95850f3a4634887879b0e4e464495f844b13e61c7c5fc8415030628a4482845b08ba289c51b8a3b147a18bc51c4a2994522b8c22f8a409453116c22e8a2e93e70fc424381bf07891c7e3cd879d266a56148c6910f0e4e464495f8a290e3e27cc57d8a9715ee2a5457c4afb883a464a4f9c9f316512a5e54b8b6708b627cc1338afc952f2a5c22d8aa495ef4cd4ac2879d231a443c3cd872723224afc514844b0496121c1fb83a1289e2bdc79786bd0f223f1257bc6bf0d724414798471f88961c7c125848707ee0e84a27879120fd2bbe57790810d563d5a577c6a70d7e3d7254ac45b08aa117c525471f95ee1c7c22889049453112c242848907ee0fe41f8824b04a606b40e18155082a0a945148af715d211445718a9504ce2bba574ca3308ba2ba257ccaf908a211745194af995c62a5420e8ae895ef116c4824a299452112c7cf8ef91d123e2ca2881f3066e28c2514caf715f20ffc5148afb0afd28a61ff8e8319e63e240f982fd14512bee19b82951d0a07cc5254af99dee0cdc19e8ef51aa252b41504af78e3e0ffc77b8ef519c2395c1eb82fd15291c7e57b8afd15f62be438f8a32a7675584bc54c3585120a1c61683f7058e) (ReplayFast.packedGroup 6 0xe826d0d06114e535b60829630953f39e46b681f11dd5269ea9e8a9f134e490a3dac1f31b411b9e3da86e71de6408aad2cf2103ba3b6aacac6471515562e73e81fd1ae156263238c1aa0bb3d9473c81f31dd53e2e294851f0cc5370629e8cd29a9b3e2c6e08d4ca00f3b4482e90071b6a00460af8010813f027c06355858c6a198aab5d0211e8207a474f5171847608e4073817322e1558688684af24951d36372874c9de70cfc7eb4e819d023e1c0fa8ef29f3b3e7c1de83b51f3955765f7864d1811556603c80750c4100461ea8010aa83140cae64dc183d2370273bc04b008e39daa9eca9f1cc9396ead48f22912f396c0f481dd1e010c7618e8896aa730b3c4275535afc64512a90ce7d1ed207cc77747b58f6a1b9aa8fc51f2b4945360b4914caa3b00a4142551bab524a24b6b5419861a0c7c39753018e4a4c02714c7232cd5003e00794189bbb37741e98e28864713f426f430f861e0c8a915c503097d069612f82868033115c91540178032005c0d2550ba236168aa83c41d158d3e7e7cf90130772384aa75c649183553263248b54a95b3a9481d83d71fb947d61929520a0eb13ac5db4fb39f66420c366907497ef30746068bf723ea3052a4fc1632365492e24d8032a14f13c427590a69f53058c0b48e209bd3492c5fe4de59e5237946f483b31bd53d36bc4914729c138067008fa91c620ee47d94f2f83a20c6c0e94def9e5e37ba700cfa9076a0ecc7004f2f9e9a0ee47975493961e2c5458f91f5162d46be0b491ae9f533ea471083bd2081360e0258049008a360aa45c02929154b9e29f92e6998f00dc01d8035198d52360f381e51b415066a0c8dc302be37a29ded3bd2b89002629f8008998700dc01c8035198541960f38e429e4700acafb4e699cd207740f18ede9cd339a40f48f229f9f419415a82bd1f9d3fe67f0904b1d7e0f547fc4fe19fc23aa41e88e969fc30f4c1eb8fe09fc70f4c1eb8fe29f270f4c1eb8f36979b3e4c8d94bcb979a2f2aa45c02d034941863248a8a9f9305740b48ea89f273e4c83082b51f913cc604c8f30a9070ae41568e08a8ff0f549f8547da8b251848a4543b808e50ea9a6c1ed1a6526666a289991d7d149e2d285a10a4e137274ac0471d292f2e9a68bcb1a9e07f472a53e587a239aa72dce5b03c63a8a98dc1dd03ce07a478852c59d5a078c72e400f82c64c6a004c00927ca003a907d145241e53ea007c03b0f7e1f2c29f94ed001e4b129f2c7cb27c902ae0558032a8eb00ac26e5465856a0ee472b5451857251361da8e56a88b066c019543f8dd22e5274ac04b00923a52a1dc049008a34da832cfab056e41929a5d34b1e5950d602882c1011d3a1ea178e87077a3a92794cf29076a0ee47954e079c0e38a415b8df89c0f0ad415e8e06a85f0ed41dc8e88a857182c9c446d18d561b42a12c5050e193e5639382e705be55ca7c9c2b705623e4a36cc2b705623e5218cc3190db150660b2816302b639baa0bc4ed0951213e026884ea82b005c0634bcd97962f340f581e71a65504e1f8848ca7df141c2e553bf8c0a2864aac808ea76b07d4bea4ced8f22437a65dd11b21fd32d665d8cb519d94cd699a8d6c996b03ec07a8cb499db33b40778d6c997703dc07f80f119754d4e0b98ef6a66b26647b2532583ca07a46c7531b82d205746e552e78c1a532278bc04d0206023a52bc45114ad34be78b8d2f1a4d39b616382cd0795358e6b18e6d03fe3d1a95fc5332a454aae0a08ae48c2b2ff461286151835491615c8e569e9f058c7a751f185d649d41b351cfa6360dca8d6c74d1115464e02984f9011d45c60138152a0b70794731501780a23e227f3c2fb01753f6e17d8ac09fa30fcc0474fc58a02180a7d3c027018d275619e89d49f1707b40f28ede9f1300cc12e83cc9edf07b40f28dda9eaf079466e4f4f82ce056c73d4f31af6a034a6ebc15d02d6375a78bc1e503d6373a725c4f709d6392a77dd41701753bde09381529a5f079c6974ef59a020f2a776c10f0b95088e11191889d0b4ffc0a74e8382de0414be14e5782ca54540994e3782ca4fbc0994e058e7a5c626a8c8f326a64ea2390c3ed0e41350e29985d92a1933d607d87af0f7e1f3c3e594fb0b5a02da679c6b30d4e3942677c3172bdd33866708cef05760ab47f34cef99c23f44158901699c30abc15e82b91fb531de7a882af1e7d31b61da83bd1f4d31761da841e98b74edc0634c59a77e24f262ac1732451314e2ae8b3a89ab182ca5f85a709a931061a78c3585820a82436d61107fe1f8c436841e985717343cf4bf9852a0f625ecc3ab083a2514b3d89aa97a7359c77381f11ce12f367308ee903ca35625e5cbcb03ee07840f98d3497974d340ef81dd1a7d004619c8010959b2f1c56681dd03c6352a267c57b099d2f1e5e38acd28312f1e6a78e5503fe3bc25e1cbed0b5a2fea5e0c2ad05723a3a5dcd1ad01692ede0b293de8a87191c2a14bb38c92473a257c4af00652df628085ca96cf1744955920496c70434a754b53a21a45c25a7c1852fd52d2e0bd811312852d0e16f8b418e8a1cba00dc04d00352cb628093d296530c44592c25f050115be2ba95190ade134257ec10f0a02542a57dc109009a05fc4a14af9822a1dc428485c495ef0d3cab44ae3823251f2457c60b023222ba56bc17d0c412b4e29486530c752b3e9d383c6959b)) (q (ReplayFast.packedGroup 6 0x28d633a867117e51e869fc9205144228d434a87a0946b14a492c94530c824adc2368a650d7a36e451a909eaef70b840195757a18e1aec8654a6588da3e047b48a0714c6186453253f9944248149fc863b0a521e863d09754a7f31cfc34a875d24b248f49fc56e9a0a618f2902ca21210a481434a852928a611b4b7486b70d5e3d9ab74ca0714d54fe639f8601027e4fe4b7d8774abfb162424d53498d661adc3578f7aa40b28840ca81d50182074c842868b240a5574320813f0e521cfc92f85fd15fa1ddc1c19569004211a411a5205a10a288489896e90d29421634e9204923b421448e8f828d3f29cc3268a828d331a6434f869b1ef5421635886b521892886613975714424214bc3978f2eaa1a44346858f2ef657f40ea93492f095e1e3328a39032607540e98021046e4ac49d64f3181e23cc2bc2c10f11155dee171841704564b62babca21210a25d4622868d2eab432c35e8f849443309c7848a21210a25d434692058d5e1adc7c1442da56208ac2164a8995124a2a842d0851836304c613978f2eae48149459754aeaf45ec9068426aeab2ff42da8beea10b2ebc84295078d5e1adc7ac50859836304c3388f091cba309c2e8940b1842421463d8183241a5fac5bc5085aa0e2cfcb1c83ab16124844487889e9eb7421435e8f5aae932ef42d68bb4ae8b390c82783b91f7d5cf66b981fd1cfd5c4e08496fca30b1cfc8c2570b8eba16d4b859240ad371aacb4d568f85760acc1568f9a9b67243c4228911245a099c87597130781252e084894a9b4f369c27884e51b65586e76d961b1e41316e0878c5a824f07dc0fe8e648157522c791812701555476a8e8b0a9dcb1d7cb4787749cbb56246044d559cba35540f28ee4ae4b142c2838776aa435c94a9051ddae4e562c8ee5727ae4e079c0f28da2ae4f3b040f58d48ae4b5c940f381dd1e1d5c9673281e11d815c8e8c093ad2e3141968328ddaae331d742d4506781fa03dc67f4fcf85760ae48334ce19f9e516467057118a16141c3bd570f853e0d9a7cfc5031f3d5c2ea9d85a2ae13013402985a0ad73115cb5c5703870e0e3404756fb87220e5c04756f188a22ddab35d66b1ed55b968788948adaf1c943948778abeb1d74afa859eadab153c3bc4a79a1e2227a538ca710b5a29e245ac757281a474c45a56bba45a43aab5cc3051291581636696c2a4cb4994a605523ac0a15aa9c6d523271a26f2b5bc52501cd5aae0be91d8ac0b1484b0256a98d7e3db2b4dc6a71ef959ee1a483550e5d577eaef967b1db607946de568983f235a265cc0f701e232e2847c4f109d6423a2b7c4e70add5a1e24884e509a54d3688d8d04a59b06143234bc790fa134a566cacd178e4b340f4934cad07201cbc5414d823e0532af1c675149d01ee239807aa3fb19748fe55ddabba578a7f3c0fb2f8929fe07c8fe68c8f191c53f4acd83062b325a7c451169d0c663b6831892b303d44ac495f82d6257a931c11124c52c763af8b1c829b05740a64939808a24e24c2c69d13094e3e155938ea14f13d48534dd782c6375a4ebc50113ad55be155956ea3031d74b7d496f844225ba500c16f140127e623c89f891a71d148c047538ea6234a1f3c2b507cd43ce21e90f284eb1d2c13a51d58e5a4752b3fcec11e1e07d4851567d86ce11c2745ce8b19a92ba622f845715d159ee0f481ed1a9159d6ba48f84ab2b5654541566b8d7e426ab2fcded02ca3d2ab2bc23d2b8e049c019565390aa0fa2b28c29f06c94e1604c9384a2a310e48a8564184c2097c16947d781e603543eb8372ac4f0424bc84bf58cea2fd276fcecd1dbe1ba474d49bb813226ea6d6c3d307a23a62267c4eb099d369e6d684eb1b4d587e07d97e6a0a71a4434a8d1d8a521902675cceb218e349429d90b29a07539cbfd90fe98d719c46354a9582d205747564991952a264229ecd030a7a14fc8294ceb99d6347429c8d2099d714f429f90ac952b33ac54a5617ac2e03fc07e902eac2f3d1c0808f7e8703517c11b437d87020df40474db781fe03c46db561582d2057475555fd832657ee0cf8690abef03c407b8cb6a35f0f4c8d755a5858e5692701ce351c4a0ecc7014a33946611445185233806e48caad2c3c90511337e66f95a503c607a47324cdf9dde39f40fa8f84999f337c66781f519e142de08492b68b8b141c2e2457b8af642daaf8c55b1281571654f86b3134d57060899790a64b0c6c239839e91fb4eb447e80c69dc7157c2e04d75850e5f726a6cd4d1ae93a068f389009cd339a474045c5821217126dac17f0c41358e2ab81d89a73358c9928d391d4515ee2bd8db4912f225c7714f9f8a0e158a675c53d0a7233aa6fbcdf71f3d56ae592872eaa7b2c9436e872eaa3b192458b5507aa0e2cfa97dc7452a39416e0da8486a05b10f40ec4f9d84c20a82708c52325f537de7ce8e11076637da2fcc5f90ac53a5e3a5832e9b271c8cb6a4d5ba05a3a5c0798db49a8b0c5cb094a9f953e35140ef905a9a8b356c0ee8d449b0b35146c983d51b093f0601d80391f811ed63da8e631ab607f478647b5aa7a1ed46a2553d83ee07c475f54eb883a2b7a803cac90c922b62784d4eb17dd366e75a8d9b03e23c2276ac35322313a5e803902c93e300d407b89f123663b541588e96a777165cbbd524388ea58c2779cef32775418619c8a16a0470ae48d94ef3887a) (q (ReplayFast.packedGroup 6 0x74c246817703aa043c4a182f3232e51840a1893b005a0a8436c8d711e8a3cf419c87d68db31b6435e803b215d532632781d30f4212340bb81d5021e14bc34685b922c92d060ea81d32442541c63d813f168250648cbc10f091a250cad394730bf92d065a09006952f16e42dd913e8c9f193c51048f19afa3a340f28f328c9f14bc3278a650d1a2a5c3d09327090d193e51088f10a5e193c5324b4196821074a648b4696832f543248bb494db0574122464f8d22063c54b87a116ae07645a091970c9e29b28cbc115232e0b3489f8f678a0217f25a0c4890f4123c65328a210a5e3d9c4788b41022a03140ec87a10d1a16ccb038a6ca89f03dca9a4b41818a1e845a08a6c91e32884478944f167617047b3852f0f421a442c2858f031e59741f8814328320762a27c52f0f42288454b84888faf5a3c3eb4b4183b204945a04f6794ca23c429787a11ece0764092813f289e12bc8ac8a210b661a32a27c8f10a5e28843d08a97289e2df42fe566f88aa44aab2ec52f232f29b43d044af8e964c048cb856d05ca0b842574a6d94da2882478c52f2cba2882197c3950e7e23c419789eb05c20a12b2ec7a1152e59bab03c1af13d644faafec50129cd54bebfd9718831b45140c69488a64f16dc2d98e74a1331d1cb164f818a0215b2469cb3b11a5315e55988d2965b148c29485c08e231c442e049578ec22d0a297c52f14c91ad6b698aac8d5b1ad484c86ad0d623d92336cb2506cd14be336852f1901193e0bb8f808a5f14bcab38a208a5f0654336852f12ae045432782cd14421a542c785b3227e0764a3980c5276e2cb41738b628c9f28840ca932703b2255c08a81990cda148c3d0852f0d2a163c2d98c57006254bc327848711a604fc26096630ada48dc5598727069a098a469c0ad0f29193e291874311a6193c397814305ce2acaa97c13d078e0b1c0474c578cda065434a89570a461e849638c570ab2121c9ebd67b08e14c9e4ab81950cda14bca398b2d1442031434a858f276e0b9c7c4d5530f292cb60ca91e518ae1a524abc1952cfa288433685b70b66255c0ec81950a461e84963858f165a15b462b8727091a44fcb87874c965b16242c7866d0b6e16cc4ab81d9033a06540cc85230f424b1c2ac872f091a1d340bb913f05ce0fb4ab0814292af2884336852f28e606543d092c70d2a163c62b93b705ce1d3623884888cdb14bc2e094c50a5e170429486410a5e17042948b3b0f420664336895714421224243858f015a2cb462b8f8923da2b4c3ce93d705ce1d34b034f89890e1224170872f063e07647c0c3f10285315e29491e52bfa45d25a0c1d927ae0ca24abc9570f4214bc336819916822ceca0980ad08ee1e525abc10f013d2d0659d8f8102863bb40ec49578a5e17044ab85911441255e336819d033214bc2e085290f4254bc1bf876105be0d9c5a0970712ae07647c48c571dd92d062e087610f420b7c2948b41264e4b1c92e8be1152631a45ab8c7515622412336c52f0f4219b4b2e4ad3947a4f4a336cad30a5e4ff40c187a1258e112c2fe836b165a12341ef8be1152631d45ae890515c2052420e866caa5f1e84963847095a714bc7b385c115a6163cab393fd0f424b1ca97965d8bfa2cb4244552f8b8214a4238837f05be0ca45a0965c9ecf51cc0d785fe8a5f1e84963852e9a3b0ba4230952e98af140427d849a8a5f14bc5324c439886315c589452f8a5e1e842df85bd2e5114be29787a12ea6074c0ea8a2114ca043c68e80210b862bf434a8509246245fc3ca893b290a08d43208477277252f235ad099212e1ad47b34c5798ae2e1c4248c66aea71e840ca8a2114ca1a542dc85bb2e5339d434c8794abab115c22e8b68a46b319c61e932119051a663b8848c8a5f14bcb9692890d2a16d4532452f8d321e842978a2114ca48d42468489032a559caea86948a5f1a643d0839b2e5219040ea852f018d5ca63d0839907361a648f6813f011e065453285b92cfb1a5451055d58b7216ec3ae915d027e5f6c869978d2cf9426684f90990d763da29fcd3f914be117c57f53f988ae5d4a9c2c2e72e1d4d2639383668d331e841ca93490c7618f434c8ad3260206bc57e85fea693122453293490d2a06540ea8afd0bf94d26a6285292187514c23850858d860eacaea90ea9efb16d407346998d323df27e8d7fb2e511e863ce87a09f03021c045814322b91e863d08c2694cb4d24bc74a21a10a29923d0c7a1259228827adc3f51fa124761fa83f3270d1e8648e8f5b123a1e845324f7d9efa5d5c35286a921853df67c08f850d423df23d0c91d2f1e28843d0937927f24e1434a53f98b6a16e42dd915d027a023c7bbc70b07e61e5248eca2125923dda34cc69912393dde7bb9084a70f16fc2de808e9eef541c9a487a11eee28829c2c195246b0754a5e86409eef4de49fe955d0b6a3ddc34a520581164e1a866c2bb26c93dde0ca93fd25c25572777c25f1cfb0b1cab947a194421e848db88c303421a545328a210f42230c8db81a10d2a42123d0d2050f422996baa86a30d563e023d0ca2114ca14a429187290f4218e4902978f0e7e28840ea946f09c6142427d877503aa51aca42831703a6076c3118795004217bc11a935d0db23e047778e7d1ae23ddc0b0860b27091b6635e8f1d1b723b5c86686d901e2538a5f9c2b724692996510975d0f41) (ReplayFast.packedGroup 6 0x21c77944d589d2135233dc67b16cd22be27488ae802713ac009575381f25d4a5e3cbc70f5d5fd62f18f4caf57045428391d0aec32d345a384a316b15b9e0bf88d6adab195c34656b792ba287401f898aad5b4fb4a89521787e2309a901d2012406485aac5c07900e6172aa9dc5b70b665a72a63c317283d52b61ca96e69acb5ab423545978b2e03746b254638452562a956c75f25593b96a318ee49e4f148c793543f8b2e1d742c8953b0ef12db65b685ad16d549ae3b3926aa7cb16442e053b18e7a5b5439752fb8e721cf49d894790ef53e6e15e82af056a3e6a94dc39b0e561c9c89487010ee61404b344e6fa70e3d3a6b2c599249516163ae872f0b0a1de26aacd55253635940f88e6ea537077c0ee8d3aa2cf164493f4eeba2ce3d2a431ceeb10c5459e1ea8f3aa10713ec80c506daec23d226abce5f03ca355a80cc55f28dd40468b3929b050200c425e4fe98e7a58b27f1c2cb2cd20a1a5a1c3291686038c97d89009c2b2c948b582889bcf385435e8de69fab5eac2084fbb8ab65432704ce09295a3abc1ea8fe88ec7162c3b14def8d4e37ba7c8d0710d4e41b27a7c7271f213cd61dc8fba9e4f5b5c792d68d2d653826a5683d307a23a42196c261065936b67f18dad1d55375e24884e5298e134a6e1cdcb1c120f5c70d4a51a11a3ee483b898714a1004681d8011203126860b289a09b5f375c6e142ab9e4a3cd41558f269343057c6e6457b86260c9c3974577934240422b9c57b0ae615dc6d74df182123f526e1cf4f1be205846e15079850a50a41405043854e0a94014808501cd4036b1d96b70ad13f562c697f29eb33d6481982ad20193d6615882bb1fa938ce01b803b1c9137ae258856682d705ac6f581671eb105ae0b581631c653ece9f28e6e9b333ecc83c8fef287e420a636cc6d1bfa0ecc70d40119b323abc0088fe89f6b3ed482157f389f617227dace3307723ed23a4c2e30e9238a4980872ea10f421c3058ebaa1f7021487d443f8e9610fabf8d41105961d0cad5430784ce1cd418357a9a5a22e028f0c68d2f51311e21d831529f130c66188c469b671e246d94bd997b25e9a75bc32323c1194639c86508c0f181c3068eb6afd701340299718a62317442e78bfea2432a9c22d8a9891a30e8c3b9484d8d8a1d54b8643dd852a116c3a886c507524c4489088d1109a18341ee51e1a3c21382b4acb0908b62de2988c75908b60ea4988969497b3112c5ec57e989462ea2bf3d34501594d6e11e8ef704754bfe0108602a3ef4d6c91c5133875a4bfc8fb83dca0fb44cc26f4eb3a0fa41ec3048eb2afc71bfc21d905d0f291d4e2668752afbb0eac318518384665ad2515c0e114563b92127c709049e460abebc75f071653e2beac2350b2208e2b53c2e92d4d5f4e1d688f694f31d7c1c195b69197115453c88caa39f0ae48e750f1913e43c4b374c3b9876411aad6c6552b595f161768262af87187c30e9160af77413c76183d51ff95ee66d2904f204a3b0c7fe801181e60042bdac33d067e3f62bd9c7250e521dcabd4cc4521155e9614f83628e071c0c80c511ba236492a8cdd19b2dc548be8aa921321de48babcfc90b0c0950ce77381f51ce11b6636c94331ed53956a838ee904023952baac0932fad37c66eb8f4f1be158f61ca95a680270ac400940af85de02baa38cb3b2801420601b80351989417616482809e1f022c04185c89cc7398c82e4127824e368c76081f11e1d049e0938d5d03e635227bdd5d726191b463688f7aa05f5d54b8781f31a9534868178f1b21023484726934720bd3bae35e8eea96872d0c16f9470aa5f0ae4a0d46d18da254ba7bdc6d11f061a9c7bd4fdba302242cb1e4703803a3ebc7ed8d0a8e031c0c380808eaf1f097cbcd55cd8a025732bc3d3f305de04a40195757a4d21dbc3b4953aa9af1af4a6b575583ee5c3aba9c2fd0f92254a9a3c9df268e254a49dc52712765592293c75d0a4d5ca67ab8a48ae4f044c9b3466da8b219b26d8c04b008a36c236cd4330db15c3e6d28f1103e23b0ab83cf211db607ccb3f56d3a1423b640f98f1eacfb38a4a7c832ea9ef16d43ae94f728f15976282842aac7f0d4c2385607a042367c19c8ff4aa6b01240228d88a3df54d40f091eeaa6b3c440f58d5ea86750cca9a558b87165492a9ad31b1cce07bc73047b3822a1dc43d9552f8d721a8c7bf550783ea07ec7394e798d7239e2a6bc6a31de13bae35c8eeaa9930ec46f2946199de0c5c014957e9e1b2d3430c8b509cc7398c0f081dd1d7d398e78681e71cc51b963b486e4a86707840ee8ec29e63077c798532783be077469e49bb937650cca6b5197821a506444550afa88617027abca2d083a297a7a2cf6f1a6132fe07b80f1197d3cf66788f57197d35c66d28ec303ca3daa62bd4e72a5d2d060108236927713fc2d048d3aa4a12223ebd7272b1658fa3d0c5e52735193e18b95a48a5f1e841b5852f0c9e00840e9452f8a5e288236ccef103e639fa297c64f0a5e1a4434686d9046a164453246d994ca14bc34887a108ca1a3432781d50db203142da87d708ee315a3ebc7a1264e123236cc52f0d1a163c3d0864f03aa1b6423b88d30dcb1dbc1ca97848db31e84297864f0d22118c34685850b1e2d040ea810f08ca08cc2b881db03a612340bb894329923bb4a39808d09c6504c36c80c700520a0437291ac8db3)))) (q (q (ReplayFast.packedGroup 6 0x514c9d644b185a23e3a05dc0bb0cba159c8b6843309624fcc0c994572332511c062885d08f616cc34981d90bf2288242ec0bb25d24d042199639184d16ce05d865d0ace45b421984b127e6064c17188eb23320b1ca2380c52a9e16cc2ff81a70e231a4c51045b38cba3e7c65e8179225e5b2a2a9c6b31da509dead981d8817712c421993f30326159c8b694470d2612c4171843327e61d2c2b3872f018a45b43889457233202ec50081d90a9e4664500819329621b4205dc433233212c4a2b93f303261d2c2b3916d0b66031417188eb04ee1cbc388896510d619840d685531c2203143a5843309624fcc0c980292332220465a853305e60ff4aec95dd1a52217405d8dc12b1925968b69199018a10cc4b245b3886612c42b3916d05c64fcc0c9874b0e5e1c44a2b9199018a16cc4b2c54f28d207644b2847b28061e522d9c4330962159c8b682e327e6064c3a5871128ae23ac13b9199018a16cc435c1d92a4611ec04591d88b67154c21984b127e6064c17188eb04ba511c2b3916d0e2206b42d9916d0d2629dc6f98f5115de39fcc0f83b526a916ce21984b127e6064c8cc81ad0ace511c17197e722da16ca2a9c433288e12c42b3916d05c64fcc0c9874b0e5e1c448cc80c5048207642a785532fce16ceb7385b290bb466417184332fce309cb1c93408aa710cc258856722da00a417193f303261d2c3978711048203140ec8553233222042a788eb04ba0bcc1fe8e110d5609040078a7d15de2d4c42e8c5d1d36352c7698ec910d60abc5044b538d7e417a42ecc5d290e2772388c43327e6466417188eb04ee03146f581b3028605dca5995c90ac651a43ca458f81ee03bc6b945678e521d2c21984b127e6064c01491991102515c17188eb04ba09dc12b8031288e03142c792d30ace19740d693ab0982573c2d9956d2fce1e522d9c6930da1163e8cc835508660b8c47582c7022a1da41d297e708f6163ca3497910f29163e8cc8769022a1ca421982e311d60b1c06285b30b1e162c386808f0e22547c0ec813f09811c4621982e311d646641638115074a064ca2380c50a660bcc0d985572312331c08a808f02b20ff40c087111472332a388d58d2bba353451c8f3d1e8a35cc79f8e7f1ef203bca3f44b1a33210cca2380c50e9637ac171937d23aa2d4c8fe885d25625a641bf81930336220461a8033096215b40d981ad2fce12c4663874b0ad214cc17182f307fa1b7c3888509015a163c2c581591472462474a818119965634aee8f3d1e8a31dc6b98f3f1ef23dcc07784e5229e0f5473f4f4581ee3d1405d8dc1a92e3172665cdc11a2233ec66e8ccb1a120ed493e4dc19b82513c6b94deb832e4ac242ed2b1018a10cc171937d23aa21744759199058e1d2c6f5967b254d37ae0cb819b268a00cc3b48deaa68b47549a283a502860444a2581cf096251128fec2e3086603148fe937cb047194c96358218cba45642574c6788de58a41b349bf9292319a4c0c9bf137226b44c089a2a98f0434a6357b7940625744f78a1d1092262a52bc45d14ad4a3e1ff928ea707047c1eb814a99eb024c01a8cf483d707ac19e97b69b83510c6e094670a6615c49c14dc1a8865252419ceb51b823ae23aac755052a20cac0fd81d0d7e3d4473f83d51e7d6076769905f07aa4022c0dd72915dd6066c0386d0b02f1af48054e7b8d7e39ea79bd1272915353673491ef1a9935fe79b8d7f03ca3a3ab5bc36f129a267420e96b6b02b2f5456c841d16a9604e08c970b8bca04c2881c5b50e7a148cb85890b2205604634a958697cf072c1e545c786d62dac5f6836b23825c7c22284352d7a19645988ba117c6171c5f3580f886a443ac06c46f082930ce21a91c097cb2f941b58c32a4eb4b6c93a80eab01707540e9948f2b66269a2a1c2d9075610742a1577ba1ae546ab9cd1b903325ce4172c2e52ef53206322959519021a7ac04cf4f06cd601e28597b32f0160163ae85a4a3df121cbe3848c9cab1d5c61546d98db247bc72a50878eb2421ac01d0a12126178c721580194f247aea29926923d54a7e21783c8a10f116c94f4f899f1212324f9c9f312913ace37f843b2fc61e5413997b12021181e7598607210d5ffe0a48b78886f0e5421b57fdad4e510abfcd27f06c2479abfbc10925255f9e23b847d08215e3e393872b0ee55a6e0ab8155004e020c072568989660a0ab2bc52d0c852c0e5f88995160534162948d04abcf10941e446158c2a304aad1c7390eed541e15682b31f192c363ab87511619405e80b95a2a5e73d146945119a232499608392649a8f4bccaf381ed03d2351a979d2f31f0550ce22e8b78a63750cc0f181e91cbd395636c95071caa4c6c7305065a0ca37ca8f7c1ef1ca93ba622a8a4a9a9f3ba48f781fb03de080c6a751ef9dd247bc77881f71ae53ba6b2b969b2d123ba2b4dc1e303da3562b2bd1ef1ed5466e53d8a87147e29544248a9095d711745754fe39fc60a0286cd19b0b4141f686c907ca05f060c81754f7a9ee1dea842c7892109315e9268c56a69b5c249a655cd8ee25f9aa83c1e32a0d113e1d6844ea6071a74b4d4087811a021a84cc6732605195632a9098aaaf1534ae651af86125e3a67ac04519e93bce08092a29c6f079c8d7491f8e4a247a616d65704752fce15c8e36834b0694616471380722fca2dbc5b70e252d9e15c9556810f) (ReplayFast.packedGroup 6 0x1e943388a25237e1d74bf5868b1252111c329949b0306067c4ce84571292244c40080250c2e11b40c1845906d6289487a81490d6e1132012c65308b20dac012804f00f217f44c584bf21ea53e435e86b71b71111e22c836b143a1d444fe85cd0c321e7c23640538f4a19c422c836b003e01cc02980790b86111c32b955913fa14c430c90bd21761adc34a824b1ee91e9622c836b14051e668ff895c8933289422c801f2df211048e0958a88b3274422c96bd139111664e8845912fa12642288799135912664e8845912fa12644d6898f0f3210d4225845b2bae25523ccc6610cb2268c4d289b88e3f19c433589fe8c5f35840f88ee08a6340e44f7449993a22724b8f81b9238111664e8971f1391113600f807500e6014c028804f00ee3b5c74c8ecb0dd23b743d986ff0f264efc0d88bd0888f007c03980790b8610deb9686952511008e0e8847503ad007e00f89c9003e0dac512401f889a007c0398053009a01dc22c8531086e008c4f78a1d13261d74b7187790e5a12641ce892b267e2672011c053009a5af439d8023088e4364b8496e30de2199429489e6888f2794223453188b247fc1b589ef12ba1d748df95b913c2253439b82d7009a014cb7189930eba1de41b7850f08b6239c50e445988b211b61b5898a88b30134027898b0e7647043cc81c5037208d45e5891a889b007c22c844d13a21cec029804d009e47043cc8659038a06e411a862e88b3007c1b591ff0ae25eda226c43723fe0dac4ae898b08b2113402e4437886e255422d897c886f274438f875f0ee61bc43d296bd004649dc3cc86591301033e0a4883280bb267490c8928803f258400f836b019e1c8c395875f12ba01744a682d708d901765d58395087a5cd4195924707e210dc12581c300b911b61b580cf0ebe257450e844b0cea2524236891106de23543bd86f12472262a067c36b143a1b1422595b9129a033c4ae82d70cea252448896e113c211b439e972a88db112c8a982951315007e4e889610ae2013402796bd0e7649dc8e08c332e3e007c29880230372071432c877b0ebe1bc423682370cca2602495c36f00e601dc4ae839d05b61cfc3b986f10ea914c639d8779003f01cc00f802500ee49dcb8f892b0cb20e74298967a92c3112c4e98961088f27a44a4890d22ee27bcb5e971f088e278a426c2d7109925864e9804d00a6436437886ff2dc614a44f39709009a014cb718529237e1a4411580750eba2c444b4802500f2436437f84bf132601cc03b89d1235256e42399219282a5adc0e781d51f1617dc987907f12ee25824f3d1bf2d7a0dac4c049d380a6013433285a113c9111e330865913a6240c4f34023ace2008c012910f2586111c33095bca58b52ac9c989cca4330134027824b08c6064c11a51ff80a20134b36509f887a582a81cc4cd1439279633889e492ef47fc4bb50338a5218ec0d694228b4b118423d820f1c524c042d245738ae65e0a6b5c1d52d5e07626a0cd6b03da07a46a0501dabb64b140f481dd1e093d06945851505ae5a7a792d3ad0436089c0e74cb1821e031a64bd0330d4a40e25f3d021203a1a947a04a1197c22d7420e8ae08f032f9c1e3475b8f161e02229cc27175e4de459f83ab142229ac2298183268a114c97689d126f2106c7928bef0cae598c062909f22460b84b9c8cb123c9114e97693790e7e106c64b92e108a61d7c995838301825a343ba44539422325c5d792e117de29ac5fe8b0908a619dc42d891116121d6c535976b1825325e5088b3f26f22ebc2949453161211b490c8c96a68b14a4a298b0908a644ac8e98c1324a62454bb54f25942229ac5d78b3f07564de420d934517f932c63328baf26f24bb4aab945316122cfc1d58cb114224de4976955728a611b45358baf1612114c59f841b192e1404970920515fa12f4a00802f2e2d284697693790e7e106c0ca8a110d16304c5fe92e117de3c946048b9b18421bfc9188afd0a02427caa34f2588364de40ca868b25c2194c320872d275659940608f24a757194c9bc89d1032a1a2c9709205072232f47b396fa94230654b6e81952b0e2fbca118bfd2aba302433a875725da16ac90687a7122222345088c212462555c321534593a2060c0cc93ab1612514c9a28970a75719dc229889321de44aa976d379175e4bb42948c27167e514c1d5921916125cbc535846d0cf2325c658c18321e1325e53586790eb22ebc1d585290c82304c329976b181243c4487878b0b9a186445388f7253a325c9be8cb0a5db309c9bc8baf14f248649bc92ed17de2ff433a875718261a14488885b1bd2509a9bed1052c614dbe29781a70c014d563459642a68b0b84995875f27021cfc1c196b504ba0caa84fc7691c513c76ad981d69b733b5c0ee81e503ce3c746dc97c7213d36ae7b98dab03ca3b2299ac1fb03ea3aba4ccd335291a266238bc7610e2d49d602e950aa3e349d48f880e4a5d33aec0ee8f5ca5531a448818694a26f13f43104c538a12020c89b93d91e1e314cb9b51fd860649b262ccc5902614666a39875d28dd45b61e19458a28b5eccba84f4580924aa2708c3b52a2a27726e0c7e7100a45126a6c5a70299332e0b894fe98ef0f5462ec15d26dd282604a93b492cb16444a548eb8a1210aa435c55b2b0521762c4914a8db700c436d45f98a02252a2d9c88b0e72560a2b3d48f24d2)) (q (ReplayFast.packedGroup 6 0x12549cf856e8f7b0a6419b8339194208b464547af83b60aa407e805f09ee000464d82c3193e3d9443b94da8003076c07e805f0002322c117856f8d4a32b2000c0490d921b1419c8299103a20843d787d300020342282c0990f5113ce28091e302264d5c1068c93055205bc01c8c9d0d921b1410b82151942322c079833d29421f4c41088770532326c161965d193e3d9465740398d921b1401c8501022a13e464f84f3192a05bc8f180ad286a0aa41638caf193632642828ca91eca236446d881d10260a6c13683d1191a328410b95b28a0b478c1638c9900422b5c64685d928c913ce01c84f9193e008464686bd195227a49a982a9058e324c2798c9889f30b347d940398072325465384f90d7632a227cc56f193e329c28184f90f1a32ba27cc17300be1b2436382bd09ea13e464c82c700e6213c0868c8b1912011401a93e101261ea408b815289f30af49a9802119263234279d39104d900e62b78c9f0d8a1b0c01c8ca90a060ebc76e82c71936326497e8021042e08546468ca119160ee419f96c2807304440b7856f193e329c02f86c90d8a13cc27c943500e6326c15482cf058e01246578c991eca00e446c88e1117e01bc40e87bd01ea0a646448c8b066a027410a80e289f305bc363850509f232bc6528f6511b221f4abb9505195915be65386c70d8a05c41668f430682464c2818ca520723254106927b19263284a16856f042a322a81cd03919513d0e6538111020e325464590611e8632a2830c1710d8e1b143548cad25fa53bc1188c9302a632842b7802f2e76329281cc6bb194d3ece280811506813e4e2778f5a84db1b2436183b904d93dd63588c949ecb1b1436182bd09ee1be27adc6c70d86178c2544f43994e0444775c6bb19293b8628386209dbb0b041d74ecb81fe03f46538c9d0582250a74cc6bf194d228e15682b1193a248465744ab82e61b1c36184a90956505c27184f10a66329c65788118226246caa8406b8d5232b202fc05f192a0574647816300d30084646405f80be0834647815b034e323202fc05f193e05940af8edd1919017e6498811191a056c64781671952046c02f80590d921b1c03488d90f52026474c8c8a80d31e4c657806b00d21b1436186f89023018c02f805902b21b2436381bf037632ac64480951022228c6478161023e32a43d487c729da275649a8ca2914706ec64495b302464acc0ed82150496328464588d71146327464c82fb13a920460dd8c89012a017c02c80690d921b1c76588110f52047c76ec021191d3b2e36486c307620f0c7654ed783763222767c1a719253b2e1368c989d3308549ab4441888211745354441886a110452b4de39c86378c0f98dda9a5f34bc6f64e8181f203ec7a18f652eae4f948b385910aba499273dd70f1ab335640fc81f51a7d35666ac81ff1cc104eeb348279027539e62f093a89b97372c1d98dc49ceb115c45a4e6f825200ca468c5b50eba1cf446892409b73064cadd451d8da65e3228dc51b0a3a1ea26a9c015292132f697e95b30c0132ee21a91911866317e1b58c06985f147c9724c018a3e44d43974b1d8dfe568a57fc5bb12f92bd648d85bb01b62c7489e98088c5b2bfc1b58af485c30b84af445e98f0e4a0c2f4462b8c5618b428a8a2496a72d4c7a84be3a40a50025e8d63d0a1256e25a5c65929891516251922d111a4c8487c8544962305bca004a9782123a02512cbe306d630ba50ec42f259128367a789c92f19280e600836b18bd27fe8338f4701f233c24fec72b0e4e042448049ef8736246a4f4c1731285279e20e88ca802f005c9b740bb802e02ea4f2c01730410b9600b82e493c7005cbd549e1802e4a6a2cbc0170b2d274e00b8e6e93a3005ca9d49c9802e2d2a4dcc0172a1526b600b95cc849f005c12749a3802e5f0a4cec0172235263e00b97868e03005c380498b802e5a724c0c017152d247600b891c92fb005c7ad452f802e14ba4bbc017270d12be00b84ae8157005c0554971802e5c0a4b4c0172df50df600b837c92c3005c925495d802e55824aac01719751b4e00b86d28277005c09d494d802e46ea4a1c0171979248600b8920925f005c497492b802e250a494c0172fb5246e00b925e91df005c91d477d802e1df2473c017240d20ce00b90f28f4b005c4b84275802e09d23ccc01723c91c7e00b95548a63005c8ea4499802e4742199c017066511b600b9174815b005c0564459802e4592226c01722c1111e00b9158875f005c897408f802e23ba03cc017225101de00b910c80eb005c89f4033802e00ca039c017011d017600b8e7480a70f541eb904e80a301447c98eea80a33ecc739404f809e1af473c404f9cf63b3a026c1fd1ccd00960f48d68803f39640f28d52802f009438f805d08b201340278025003e076c348805308ae01dc1fe807500f201cc00b970f159a11e423d836b00a206145018d5f0c623bfc7338f011e0a0ebc830401f88b20dac02e801f12510176012845906d6283200fc45904961e94012836b0ba2287400f8499237e1a344f795c708961c6a00fc05308b20dac00f958b13c243dc8bd8913084e227c225879880a7014c22c836b00b9014e029846d08b1014e22c836b140611641b58a1d08ba013c01281db0d2205240288e9b052a3b0c22c836b00a611844ce405388b20dac4ae402588b20dac50e80530a52) (q (ReplayFast.packedGroup 6 0x1c747988c8a80df0004647804700be408c0378c9d057a1ecc657410d8eba03f40788c9d19161dbc2c3919680df00046478047293d01ae01c8c8d00d21b1c36184ed282e129c2f2853b195632240e186bf192900e6034803b0d8e1b0c0358caf09e2129c01c8c95021a327c1128001191e011c02f86c50d86278c64e82bb01fa01bc47086f6821b00e464a86c70d8601a40358caf09e2129c25481790076000464786c5057a136464e810d194e141c08a8943286a0b1c64d8c99271e1be419ec8e1104d00e636186c700d201ac65784f1094e06ec644853f007101ae0bc806900761b1c361850b00d6129c2548533067a329c0568c9d0f26327c26c88111929136615c8001191e03f432694e3195610ae0d98c92867b1b0c363806900d604342534225994e043629d853919120724655406b82f21b24361806d09da13946538ca5015a32740358c9501a2044c40f94f11026326413582fb1dad02e60ee81e503d2324c6459567195901ae4a384f280d300ec0008c8f10f221cc43a88250f9e201c0348c9500d6138c036806709de13b427884e51952329c6578ca5017232740868c8d01fe04240878c8b191207944de94fb066a0ce42b884d9193504360008c8f008e1b2436381192f121ea40ed81e5012224dc64540ff8002323c36486c502f224a42158c9f2eea326a05cc06b09ca32942788caf09da329c2778ca909c601a443787e510e61f3c0008c8f00be0454056877102f23234c098cab28d24f446f8911d0ae2322464595dd29f501ae0348c9510e61f9c437803b0002323c0358ca9044a14146468179021a03f407f8ecb017232746538c9b1926278c63b8c9e821b00ec437806b19520004647804700be01bc08684ab193904360008c8f008e017c437803b00de0aa40358ca90a0a32340bc88751286329c0868c8b109e142c65797bf056e326c64c834f274d04360358ca90a0a32340bc88710f9621cc43e803b0ade329419e810d27aa32222b7c6c70d8a1a82282c03b10de01a464a806b195221d4403856f0a091a862ba84d08adf01a464a886f0fca21e440c8001191e017c03280fd01ee03fc64e8c89194e278c1d39813193e0ec4655826d0abe518464c4505844a5e22255c2b90576327c3c98cae844b0004647804700be07740f281e71926322c65097c7193a03f403782ad05760acc64d8caf193209741ae8b8a80d701a464a886f0fca0004647806b191a04642f193f48217182cb4340b981ee06bc644406b807621cc4378069192a01ac6498069192a06cc3588caa80d71f9c0008c8f008e017c36486c7029a077408f895f0c161ea46568ca50122026404a8c8b19121664081938101ce08cc650938319360d3c89e8c9d195e03f415d806e80d321cc01d806b017232a42f18069191902e643c882501a221c43e5886f10e600ec0008c8f008e017c36486c7044a329c25580ed02220414085806f193a322c64488a305720acc05c80931936327c64c82f30f5245b408c8c8c89570894653817d10f22094068887310fa00ec0008c8f0d8e1b1419e8ca529e613446568571008a1a5219ec86f10f20004647804700be1b1436184fd24520aa403780f50202322c64e95392fde32ba112c06b0bb207ae2838ad681a3000464786c509de13b427884e51952329c6578ca502fa044c47589c929e2326c64f938f193101ae43787e50002323c03593a9191901ae439803b00d3000464780470d921b1c0dd81a71912324c04a811f0f5101160008c8f008e1b243638213043a324c645811f0a0900e60df8caa800301a401c820d192605bc0008ca300761b24363811b00d6076c10a8c8b008a02643d487ab10e61f447c98ca90956176456b8ee109fa329ca6c8ca480d74d5c01cc001194600ec36486c7192a00e40ed8021191a01ac656822f044a322c649804501e2026408d87a9100a5e22035c6ab192900e664a95b3191a000465192fd195213bc2f18f5b10de1f94a709189192500060008ca7007201ac64a86bb25fa32a2035d357007300e46548001194e01ac65682191dd501ae0008ca700721a846544039a6a6324c0688c950002329c01c809900d500e60688c950002329c01c806b991608bc03540398002329c01c8c9d00be1aa40f58cad04623282068c1db0002329c01c8c9d0d921b1c1068217043208546498ca1195a322c19e804501322564a2f87d1022e048c3d580371919000601c8c9d0a020004654856f192a478c10682a919264bf40ed8217042a3284645833d01e6026406887d3102a20843de8c9b05860afc64f8c9904da01a22b7c00119524bf401c8c9d01fa000465481730a02076c0108ef70c42323464985d91e9913ce3558cac8003140401c8c9d00be13cc64a87af0dae0004ad98c8d1e8605c464f856f057203f402584e9178e1f043f0861902ae045c9fa4bc78d8e1b142748bc69e8756cc039916f021e073a36bc037006a3234644816d04c3043c0394001800232bc27b8039193a0aec2798c950dae15ba000c4f3192a00e464e8f430002326c1308ca51eca1b5c1598d0119313d9636285488daf012c0ed80fd00be1f0440580212f123232130c4952a9a1b5c1304001855a00027a1c4f31e863252130d59304c2136c39747bd8d921b143de47af807232742798c95010a022415494d50f5e32bc4758c9b00023d0e274856f994a) (ReplayFast.packedGroup 6 0x6022803b191a01a4654806b00da02e464a8039195617840008c8903520894649400180d232a401d8c8d007232ac2f0804500da02e464a811300de01ac0008c8f02323d94023805f0d921b1c3628e791aa61f6c048809310fa322c49b810d01c900e602280391946140403680b9192a155c08985c30ae201a4654806b0002323c01d8c8d02323d9402386c90d8e1b140e18c890132329426b887f0f5602540d68c92813301142c480d1195901be0ed806d8d8e1b240008c8f0076323408c8f65008e01a4654806b0be61fa43d5803919460114362806d0ae2135465285890b1a32b464580d1013232246498fbb036e1802036c6c70d920004647803b191a04647b280470f561f740348ca90072328c022850115fa322473c80931956322c2ab954480d300ec02280ff00da01a4645806f0072328c6b1971281ff01b40348c8b021632940378c890072328c02285010002323c02f94e92a66252c2ab8c93043a32ac5048cac80db01140348c8b0212042c652806f19120004647803b191a04647b280391946140402386c90d8e1b142b88591195a183426b887f110622143d588250fe202544798ae31926076c1008c95216e32840be833506ba01ccb7f8c9a80d3042c652806f19120004647803b191a04647b280450072328c02386c90d8e1b1407780930f621eac412887f029a15c403484d701fe134405c8149195e01b464a829b02fa044cb2e8c9a829b1b1c3648001191e00ec64681191eca011c0378c8901261eac3f487d10f52042c652804500be053413688f3293a26f4264833512720a3c64d93a7193212ac15a8c9d13c6327a136c0450002323c7b2803b191a04640378c89008e1b1c36480930f5a1f2c05c8c95257e53a20a6c6c70d920004647803b191a04647b2804700de322404987ab10fe03bc0858ca5008a00e4651806901fe02e46578c950e3e1c2cae0410b80de3224022803919461254a728cad01a253d207ed4a5288503460008c8f0076323408c8f65008a011c2b8858d191603bc04981ff00d101be0008c8f0076323408c803919460114280805f0ab6043c07e85d915fa3bb48cc85710b6602f439f813101a21f6c657887d01fe3294bfd806f0dc103fe36386c509d6134207ec0450072328c4eb802b01a2156c28084c522121d14aab919927150346022803919464424179810f007632340008c8f296a326406888170fc20e9c1dc8c9f02fe24aa068c03b191a1b24361956f2672326c7d88c9e807700ec01c89d48077011401c8ca30002323c654806b01a2322407e8cab29463294274803b037e221464a87f1029a10aa068c0d100d6011401c8ca30002323c7dd81bb035e329464a8c9309d2353401d40fd8d6203f464a40d18072328c2fd8cab1eea034464480fd9d9e01ac7b28039194601142808001191e011c36486c7023e02543d587e90be6076c0fa81f1195a259464540d18072328c2fd8cab0d6206ec64a406f821e156c24a914b2a96162c2c191f5111501ae02280391946000464786090c1632b442e8ca4808b011474c8c94808b00e4651806f1952140c6538001191e011c02f86c90d8e05f40688c93023e0114644803501f602543d587a90fb61f1c0358c8b020a01cc15480fd0f76323427395032742350c652406b8002323c08f81f100d503f636386c90002323c0688c93023e01146448035008e02543d5881f194e03ec01c8ca300de32a4281805f010a0aa43dd80ff09ea32ba022c04503763232022c1c31956000464780d11926047c653805f006e03f42ec81310fb6042c0e1804520a508960008c8f008e017c364811f006e1b1c6a98099191604c43ed887d01221b146a8939d03b632b4b309517021b15c426b8ca481fb01bc07e8ca882171a6c65640fd8072542465140d1835a329c3598caa80df1ae4653406b81ea00e46518001191e011c03485710aea452c65240698d921b1c94c403b8d8e1b1430584d280731b1c3618069007232a42778f93094e3234112803919521b0c363806909de12a42ef8cab1f2632340008c8f0d8a06cc649811f037e325405c806b00763292035d4bf0b4e042a01dc06b00d200e46548f93191a1b1c36184ef094e14cc25485df195606fc64a80b90002323c0d98c93023e00ec023805f0d921c7427d90831916170c64495f7013204543d587a9193a1f443dd87c72f920dc44de406b80d200e46548f93191a1b1c36184ef094e14cc25485df195606fc64a80b90002323c0d98c93023e1b142b884d5194a1c742c48c8b195a18249bd403980d21b1c361806b194e141c0378c9502fa00e4a9484a8807301ac653850700de32540be811300e60aa401c8c8d09e213940688caf194a207c4e494f11026327c1368c9880df01ac653806f0173000405c8c8e80df01ac653803b0002323c023805f0d8601bc64f89e3193a1e4c07e8caf09e24332037c039191a01a40008c8f0d8e1b0c0378cab0bca12a449e939b09e232941ea8caf227a326a037c6c70d8601a40868c8900de14cc25384e5194a13c4657806b194e153c07b8039191a0004647811900be5e2ca87944f100e0ec41dc82f3093e3264bf88c8b0eca37c2037c0f700d6329c0008c8f0072323408c803b00de1394652871d1916127cb41410d807232340358ca70a0e00ec02f81b727a2157c80c8c930ae2043403784e5194a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52ba241c6910db2606a240c39b00ba1c2404f861d08fa014c0d183f90732180c8c984b5090214bc329868d0da112061ca805321b24514a31962a813f068c1cd805d0e120fe41f8847708fa0e2c1ca836b00a61384241853b013e031c9d6802702a608d45e5981b090244dc2b2d0d90d2914ee384978f2a861e442b2852e89c30174384978f2f660fe41f8836b02861e44017802d004e0494bf184e12a86039c29d44e18a5e198c26186430a1a13843458480890711f402981d90736017438481a32f1e5ecc1fc83f108ee11f41c5839506d6014c24195430e7a15a42818565adaa1b42241c6630906073cb338ef7032a038cc0d8ae913321a9c6b841a3873601741fc83f108ee11f41cc838b072a0dac02989430b721dbc3b489770a0213ec29795692f0a068c2b2853b0906073c9ad916f0aea5ca453a93f91ae115d630395dd150d14ee29781b3004214ea2b2c52f25fe180c0d9853b846a2f2c8cd41a38346180c0d984128347198c0d1819f2e2d120e0e7958503b112069fc8d7688f71cf42b241f7968e2ed44658b0a80a7120c088853b073211ec1b5838b072a07dc029848122260944369807900c21e54bc792290a0610449188505246e36645798b2b155a2da435389e68a77014c125890483ef014c125890504960944029848307324cb403c81f700c21b4c0dd81bf034e5ecc3ca90530c82140c7cf8a3919d62dfa282caad16d2107459544ef93721a5225cc4b90e0259a2097c74b00ee3e04969412793de1e52029c053090211ec0d384130496049c02995b3034e06fc0ba848308f60dac27a838b00f21b4c889879509561874640412786d611ec241824b00a6069cad981bf025e049c25583af869e444a097c4ef075e0e6409743af849611ec24180532b660ebc24084ef1c1228441c7812e89df0ebc241824b00a6069cad9817509020b04889838b06fe0d3c50880610d66366a1d7c053049656cc0d381750902120c23d83af0d6604bc567834f00c21ed2097c053049656cc0ba848308f604ba1d7c48108f61c82097c6b31ff2018605689430f29014e125847b09061204030836b28ae579c029932f2afe13bc5ae8061090604bc240847b28ae104417780330e5a09443698079249e1e52097c47b0902065c209406180a601841c5837f06d607dc5089357075e120423d8483207605947048eaf0a7604642778faf2d5a04ba030c36b00a6120c23d8061090240ec28291131fbe0a542ba8395110d15d62bf81f729d62d6a030c481090611ec2d383af00c207dc1da8b2e80c307dc1d783b502ca014c088847b00c205bc978802d022e30d409787e310b205941f5951305520abc15e80731f1a3ffc382828480c3444c28283af076a0594029811108f60dbc2ba83d513ba1f843f187cd10b20faca8982a9057a3e347ff875922c620c487788e30b060e84179831700c233e22c1c48109060e5437f95a48aeb0eb41da816519223a4c15783eb10a61f744ef812f026644ac730811d23a606b43c285e71d8114161d7857506d614140fb83b515cd14160298481090611ec2828ae709de4e9c2c1457586d64d5c029848308f63a9c51f8149162907de24084830791014e240847b00a6083420985e080a7117427a857503ee11ec24091130bc2044498683990906044423d82510da61e5491489431fc2436435386951fca014c75645e18aea13ca2d3d1130b074d5c70445058902120c23d95af0a0a38222bac38b08ba13d61b58a9283ef0ebc24184f5071607dc1da85752bce11745234575890612041d781f7076a0f242b7c45d0add07de9ab848109ea0ebc0b283d3090611ec7048eb12e420d3c2828d3d0a763a1c74482b503ee06a4669948110ae544a0fbc4151cbe07dc2b7c451148513d61e983af0902120c23d84f5076a4d5ca1793a71c1113d624184f32bce28a2279c45108b618b21d7c3af04964d5a1d7c48308f613cc2b7848109ea141429d8583075e284c71143af89e60b041d7817d1286248428184fd09c615d47038ddd0b4e37146e58dd11ba61b3424886fd11b6204c43a826f094e0c0c29c8cc1038637622d3c11107a637e470e8e1f0d9a1a9c37e8e2711b2169c3e787f31bbe54649478d2b01220d3c10e80e28b4f1acc0d68e248b07120c23d84f30ade185c35c85750f2a094405645759c420f4c6ea456fae420b04240848308f6386c6e7815f0a0a14ec2778dfd056a0fac42b88c50ade38fc3ca86b90d5e1a8c71e8e411c86314c056456f875e248428184e31c8a38ec37e453ba74e0dfca2c450589063bd227ace191c560f4c6e644f39b8613cc70683d51b9d13ce1e983d11b8d12ae6d684aa89df31b456d44d98e0a1e5226bc4d71d763c2c0f9907089af4cd478382011cbd134e06283290e1e58cc2808446899303144f244bb8b26479c4fe94cc89573fec6d68ec107aa4132254d4cd2909127e285849888570abc12c83b311da0dc6b9f83e4851f523c0e7426d8262451cbc441f183e24e32112c501299d05362ec9508821b55c49c993e882170f44a4c8823139903fea93947881a313f456b40b9935a24bc3d987d928d10266b0f93a080df0fb4b7a83c680db124427284a480d7123461340698e8612eca2a92810a3e19742b691bd021e1424039861f1775017e2ab93d2808b0b1c1d7403b80625a2201cc55b0a02043c8cc85b328e5) (ReplayFast.packedGroup 6 0x2fc1ca838b028a0f24095864506d612e449a92310346199411985898eb22c32097c0c5025d160e1f885888817102c2c144af818a12ba2b9c59d0ae518260ed8ae88be7056cc0945ed8ab64662290c521280d17ae0ee8c5c8bcf014cb55448780a6476213ac275017512162428053090d17869808b428b4f0ca4528459786521c0a2c4c3952cf9160e207898e895f19742574573820e4eea2b2d53d051114ee394891e8907029444042338c2e014c243844b0f4e2444487889d24ba310c2f582330f0e128c2f68be484672b0461c8c4d2d422c6a118c09f00a60e6c1cc80a3012205141e4838b0e7a195c0d9813d03921a345a0807913de018480685030f2905161e4839b2e5e02fc8d5813d123502fe1b592ab0cc5024604f8053090e118c051839b07320e2c1ca836b017e08c411980910d16034c33184b90f2a246c09f818081a71cf42da95430a3e48f4b7192f509b9024605f80a30d1a195c029839b013e0e2c1ca80912dfa3e22048c09f00a6121c05f823108c6112c1ca836b012244540698b8d155a2da4bd48b2a81a7034c35f90411fde0f5475a40d39e9239c41ea8f388123028c029809f017e1a343298633090e08ac11982310cca118c225864507160e541b5836f0a0a02443ca879b009e1bc437f926b07aa0b548a9862d15ce2a6cbd38b1a8123014c2438463072a0dac28281db08960e2c30b911524a6310c3d38911121e2434489888d113a43bc3db80910d825d240a280790a0648c491b80d30f163ca4a0685ed15a905160bc850d039e48c4a6480d3968e2d645a48b9b16a10246a1d839507360dac02986bf1b0a3f240788245100a1f3c048807913de138c2819231246e3f045e6409182f214340e79231018e51840488e0101a62d1cb778b58817f027c029848708c6028c1cd839907160e541b58481097202fc2418aef028a198c0d1c195034505161ca836b0a0a0e6c1cc84b90896028c029809f0716445432b8c45302a109c455981f188605148c386291669120e04f805307360e6405183950716120405f84b9090e118c225836b0d32250c283876f0ed240644f496fd02b2247cab4872f1c2a155c11b9721030650ec32b8c450aca3d7484690771f7232fc38940bf87360e6425c8053090e0dac3ae8f8b2f0201cc0bc80bf0b6a5cbc33140bf86d63e2c2318395300a3c9405f8fda89033e2436841a38736068c3ca86432dfa5eca0d1c38b072a0e6c02987670eda55a44458b41039d049e09f8126817f1d741c583950346155405f91ab2302363417841a38eba0e5437296d08147014c1cd8399013e0e2c1ca836b034612e40518487089612046b5848323e6074c0c191ef0a76118cb6d822b249a31142b291e10d6e3d722b2d8150c8e310a29dc09f00a6028c24381a309020e6c1cc84b91ad6120c0e9822323de47cc1ca838b06d64aa492685652b4a48c42ad853a8acb014c1cd8399013e028c0d18481097235ac24181d3090e0e2c23891ef23e64aa4926840f0446444c1b582630a62510c29dd19b130a577a241c39b073212e41ca81792b9214ec7d34481813e014c051848707360e640d184b907160dac1e4802102f224d403c89ef00c248a429d92312f660f1caba81d523de5b8c24184710d2a263451c92211b7a34947c295df2c2a1202241c1db032a08ac62292211f0a2a546de8d25090315cc907419d88e21a544c68a3919d5028e0d1809f072a0e6c0ce80a302e614ec7d38152814712041cd839507160674889809f00a611cc82d84390852106c0d184ab2a42120c06393ad0dca00ac05182352e76292c5188a412dc6578c4654483aa420dac2418e05290a08d48cd4483aa42156c4858575290a08d434a8573149d12061cd83950716067404f805308e6416c21c84810732068c25c836b090614ec0b985650aeb1e348d54565a90a08d45e598112b2914ee39e839900f20184270c5032ba251b225cc61d0c3e01ca241c0c728c2028c21d86412442187c9df419d8716444c0d184830902027c02981d126a610e4214847307360e2c1ca836b033a12ac25c8a550a7657e42869231246e48048268f691f7a34544048e408973076c95b91dc833b068c241861f0902014c0e89353085211cc1cd838b033a57e429d84e115d24adc25c453bac9e065434644e186d6565495494388973076c954869d1ae106760d184830c3e022c240809f00a607449a9842908e60e6c1c5836b244206540ce80e30d3e2ba4270832309ba12e42c48e5a8a1b187c04584bd2c5e00c4abf843a89c3014c697803706d64884007838b072a12e43b892050a52510c17882570d6e3cec6b48f6d1ec633a402880ef27e112e635989988907068c240805303a24d4c21c842908e6106c1cd8399013e0e2c1b5807913de0184914861d0a063e7cbd9911309064884bae819d0c76038c2b244838956120c900807e890311cc20d81a300a60e6c1cc809f07160dac0108179126a01e44f780612452138c30e97b30362071ca5386412226488474a84ab085210e4240848395da2c8c5b088cb0ce22f92240d52109562644b0a86bf1a3e27c478c41a380a6027c3ca877114c9027e1cd805d0e12068cbc7847708fa10441cd805d0e12068cbc783f907e211dc23e838b072a0dac029809f0c3a12e42979113246e098c24080210bf606cc28686530272120c11a82390b2e)) (q (ReplayFast.packedGroup 6 0x64c0e74721885a25dc8e0870f07921c8408980910a5e1d24ada87678282198a3a4c1b325bd1c86387891b0f2910b63a480730a0216e4918868d0d2a572c7ea842d17ae0e74176872119911d262dd81150e420f1c34a8fd5085a1cac17694f905051d1654c8aa71572212456147218f1e5e347ea86948e1f1c3c38fc79107911c4e39682ef05da2582387c1790a0e4b2a382c2c726bd1c0e08a941e8e03011c01b92728df3246c3bd45ed8a0217b2220ca6908825af4535444194d629a4531971f238259dc32c8a4d148a299c22086288db7173447d84cd0c32225236bd2ef24451b5636d94dc8d931b3437e46c79ab2080410181fb1a651b0610182011a911aa66ae81ff1cc91a8639193488d3f428c0ff8da28d370d8cabd83648c8f5e547d583bd20890cce16583328b4b083c17181a9082d15ce76d900f07aa418a107c2e3033a1a6c107979d0ae5083e34d819d041e15ce3c8848c841f0b8c34d820f08f21042107c69b090a118419494290c8e45240ce817d0d3a094c17196651d2e4fbc8ef8deb029e09043a484170306083c2d28a770ae62414c0e8a05100630c234ec19f28791a6e17196650e92309a0cec2e32cca1d240ce84110d3611e4613469b8d361b420cec69b25b21b4434d82e32cca3a5c3a4930128520ca43ca82cb082e084461392d50b4a069ca128603033e06b40ce8a77244228945f2861921951a6e34d879505c63a5cb32869d0822105c23c821128e11a7629782e32852105cb328e970e924c047148fd1036611b234dc2e32cca50a419482cb0a121c32323c6472825196e0d9852e8c8f54c40d392b08c670ae41578fd880131794278800888db180c297819f0cc5046608c846c84ef083413b460d915e42e22cec3c315e115d66948f6f1a4e07a4979457394e236846ad451d82ee580a270c73d09c1143639e85688903111cbcd446da612107a1cdce7b2f710e6652b8a4c86631cfc19842099702082457942f197ca30a45bf8b0b109230f2152c9692b4d08ce22889f2846310ec58e825f2d6255fa0d1d6f11759062ea0796350ef5060621e8484829706e4510412b81d21d744804127824e03cc67e41279b1603e465b40d38a3a105a05fcffd204a0ce46d240a38146426c351909681471ae435390a0813f19e48854091801e1094a09400f80a60e6c1c5836b013e028c0078533024e024495484712c92121407481cd0372072c32b824d1a9e28e47b58da51c864ecc68b4091824e003c39e80bf0146014c04f83950716024423981cd0372072c32b812b0f2a27bc3b3818101a61a34ab4823a81a73f6c11780d282570e2c029800f017e024423980a30372195c1cd85750d1a45c2093c0bf024e10a4048412787320e2c00782a5017e028c029839b013e0e549549649024e052c239812b031603a41b58aef09024bf40d1865714ed068eac692f3303e0ed4595418b86d6466a095c14b08e6049c1c5800f00a6027c95480a3072a12040bc81b313de04aa0a5c09f028b10a42424127801e0e6404f92a92c92028c1ca838b2aa625dc2ab854f0b7a052c3ca944309be05cc17682ef0daa00cc205812903721212007c0bf0146014c1cd8399013e0e541c5836b024e003caa986e500c21e540458159240a12e40b9850d0ae23e2c331860d28865cbcb9089fd049a05142398a1b1ac90516a1d8cc7090a06e4b2a8bcb2afa08c40a28cb92366423c6d3920f1a3105168b98f9b20a1003e09380bf0146014c1cd8399013e0e541c5836b028a01e44f784e32f661e54bc7924f097248a4281866324620a94144826308da190c0c5842908e60734178920303b637fc0d19173001e08bc65a8d830466597c35f8fa8846746cc9a59364801f37fc007823285e30e641ca82890716014c1cd824d02aa003c2ce82f0831702fc04f84850122105c6b24145824e028c029839506d6022c0a28663031615cc2398d65033e073ca1e93ad2bde18cc34a94752dc515ce0458145072a0e6405f85730c1b0a0491b8031097a48c22b9c57300a60e6c04f836b0146051424281b9039a0e2c0c5824d02b2022c21d84c50b3b35dc97e8bcb1cc61b64074859d1202166435f876d1cee33a47b68f2d1d021c4c7b0457380a60e6404f836b07160e540c5824d024e02fc6bb850d24620a24178ca49263a1afc71e8f352095093622584850852480a0c5c0a300a60e6404f836b028a02fc04881cd08e610a4331819503b605640938645072a0e2c152865b0316093411c82350a1a1a2c31994af294a48c49358289240608ce74a81a3214e45cc11891b3260a03dc68942319e963cec6f6931d24fa39ca0d1d6a92139062e05f809108e6014c1b58429071605cc9018d76828b022c093805307360e6404f8395071612e4301879503021bfc25f94e7005600bc018926b05e2486c0ab412787360e6404f83950716052c0a284b9024d052eaa989b500c1051605f80a300a60e6404f836b039602440d98663090a3594a1e86950ae24fcc1c582a107fa188c0e4802102561db44f7857302b205e465a804f0f36218c08f89bb028a062c3fb87f50fd6201c0a58a6d07aa35820a2c863009e2a7c0ee86b91add04aebc78416817f028c1cc809f017e04ac21c813d0366121403089ef1aca5e3c957412b813e10e41e440bf8872027c1e480bf0f2a04f44f740bf87360e6404f80a30462) (q (ReplayFast.packedGroup 6 0x519c2b894d310fe220c43a88252c424fa414e8f3304ae127c24095be80d70e54284833700d633c44ff858f2aa61dc416794690f660d5c1a5858722d61c32035c337072a142403180ed297a00e47b980ad1ed6042c7a380f31ae602749d687c70a66157ca4286cf29a23e14b918f791de24fac6f98929038e4a5c035410ba97a554c3d985612cf502b619b839500723dcca5e85090216554c0568771059e51a43d993d10ec215847c293cf29820d1c6b98f3f093e0b444f481791cfe37cc0fe87a085a30e5408585090ee24f44510410b866e0e547a380f31ae6027408586cf297a5214b9180ed275a157c284844b252e309c02e848a821703b41ca8337297a3d1c0798d7326ee17249d6855f1f0a112c01c8f730a12018c032833502163c5c3ec8f3f093e0b9c16884a71e66273440f881d0fba20dc1ba82f91eba06d40e38ef11be6046cb8544a78dfe0a0a168c3950a123d1c0798d7300c60cdc225833502163c5c3ec8f3f093e03b49d6853300723dcc0338df11ef21c3424886cb094e21e441289cd1e660b4434d897d1ea1172628493d9299a17223ecc09d06be0d6462d469b9e2e4eb42af8f851e8e112c01c8f7305a20ec409e8df30bca2fcc1e88d011e7d0b46a2c8b290d365b048d28f0e82173dac16282d105963cfc7a88f330dae042a3e3c09d06c20d6c62d46d79e663d441d99249038e3d7224fc3d707a239fc0b88f5086e33cccb6181771eba23740e39248866f0e5419b858f1ae633c40798f47062e1dc428494730dad0cde179839500c60dc44ff849f290a523c2c9858723ea15ec79983371eba3d1c16282d11e7e3d44215c42b07aa0f4473f822d1ed50cde1b889ff072a127ca4285930b0e15ec7ae91f51e6602743678f79291e076c179850901da3c5c0bb83371cfe1f1c57d89291f0650ac6f947c786e227fc1ca849f290a164c2c391f50af60bcc2848f171e663d740bb87c700c601941f58f50893f0e5407682df093e1f642c393da893f0dc44ff80c506e227fcb4b839486e30e543f1874b06e25334a3443718fc60e5424f8cf1059e02b417982df13fa5294184830b066e3ccc7ae8e7f1f3a3cfc8fe8df313a20dc23f1c7b307290dc67a883d506e1127e18f830d018a533457c439580c63dfcb0b80f501f633c41ca8335069e0d4c79f8f6b0fc60c5c18d8f331eba127c7a883b30215127eb0b80ed093d1f8e1ca961701ea0d5c7bf80fb19e20d2c9d685550d663e121cad617059e03b41ca83a1001e0e721cad61701da0e5424fc49f0da11f1e0328853102609a49b1825717163cfa1cad6171efe03ec678831b1eba0c5c7998f51076603d4a4782cf061a0e548af82f303b602740318065090a47bc4ec8ef11cfe047c1f587ef10a60f544098f3f04d2095c6204395ac2e3dfc07d8cf101da03d416787c706360c5c1799485072a550c8d390e70fa63d447ae8f33076603d47bf80fb19e203b4a47806300ca246c1f5833710a639fc78487dd13ba1f6e7c281c91be51f4e3c986d086e3018c03283b306e24d8a3e3d485074212b6aa193ac82ef0ef41d98df302ee3d4219bcf5d00c603b411697c102e205b47b58ef11bca21b46f941cd9e7e09640798d7306de27fc04e961701da3e1c0e68f7322120bcc3e084ad066a0cdc3679485291e3dac7bc977f0ae2164c2c381db29a208b42bd8ef11cfe3d7408f926d09aa37cc49a8f828f830dbc4ff961701e635cc04e910905e6156c280806701da207c4138813110a55bc36594792ff6539c2478f792efe13442b8948528a62502256d3e92fb23de20e6cf871e7e03cc6b9836f13fe018c03386cd0f820bcc17c93ad1eba071c0e681b50a6637cc7c28ef1023617949e684ac8f833e1c366806700ca55c440d88e10df903d66db8f7f01ea35ca32dc1b10cb51ef686586b9218d1edea0892370ee91ed60f48ccc8f631b14b5247af8946173c84247aba1d614d418347a99b2e34c41dc8d7c8f373c9c321404197122e645cb8b950d8a5c7c39d96bd2ce219643308c3317062c9c5c78b7b16ca1e2c0204701883206d420843ef82b61c02048c03b07de1dec3c6803b07de3d3c20b819f01221de439e877b28621e3c29790df0cc5024601d83ef01223d3c20b8411032658a21f7c3ef028200ec3cd84170e565e3c32891af0f1e0f1a3cdc3ef001e064c09e879b12361bfc1c6846f082246bc1e387930cb51e6e0c983ef001e067c0d9943100765e3cbd9841108de2f1451c92210d221d9e86386bf1f090fbe1e483cd0ece5f9c1f789e1235d1e160a4804e8ecf0f343b3841705d2531c0e74767879a00ec3b384110e5619448d747678e3e103c01d86d11faa57ea3a4d7ff18251c869348109233a04aa1f6c3ef07da01ca387cf59192e1a941588fd88c6f1224220446daf6a362419b8d8e885b03e41bc403b807606761fa813d079100ee3878f770075043e338866b181500ee4bb91c10e1e00ec00781152d4e5ff40398411082e14046fa852f08da18dc3b3403b885a25dc8e0870f0e420fc4087940125ba14bc0db819d0e920f0c0cf86630f1e180cbc6803b0a021044a7b92fb2c52551a3a4c70f0a5e0fc496e81b30799043e390842d12ee470438795b5021e566c1e6843b130231143b3852f2eb6050488b87270e5648844c38ac11392596492a410f8e420f0c087891b2f1a5d6a087c113021e) (ReplayFast.packedGroup 6 0x3b405695f10ae214042ad8f3301fa35cc0798f4700d6019c11391411ef25dfc268848f0dc212fa113c88b232e0bcca7386cb2add073607e8d7301e63d1c056806b0ede1da4a6f81cd0ab6465c677849701fd07360358f8701fa35cc0798f47015a1da43b794df00ce01947b982271e660c5c0e6825f18b5089e36689cd067a1bf20e6c3171cf901b6031806507d1017e07e8d7301e63d1c05680ed066a017c036876f0ed20e2c1c3838329be52f40508c5b221259ec2de82e71ed604ec185406d80be3d440e6833501fa35cc0798f4700c6019403683551ed60f44be6829c80db017c0e6833501fa35cc0798f47015a01ac036808d09f614047b98227062e3e54a5e93b70b521702036c0fd1ae603cc7a380ad00be073419a806b00da3dcc11382c71f2a4f3a113c0ad00d63e1c79986d72c0901b607e8d7301e63d1c056805f039a0cd4076855b2be2340c365806d11161b7479986d72d8501b619a831706e20df202fc1cd066a03f46b980f31e8e02b407682cd066e01b47b9855b0a02262c039822711ba57c402f8d0323da1b2c18b8370844f0e0c2d9406d81fa35cc0798f47015a0cdc4f1806d0ede0e0cbc2855f144101b624e80fd1ae603cc7a389e31f060b340e6833500d63e1c03280ed044e0a6440f88270fba21d4442806d0ae2534c7bc84fb13160d046f98e7f0bc64ea2036c9e31f0602b40358f8701da3b8c7c285df2fe63de4036893d0a661b2c366895b2aea3cca113c0fd1ae603cc7a3828b015a01ac12b82591e660c5c1138e7c866f03f46b980f31e8e02b43b0875f11ba3b8c188c9e30a5d073603580ed2efe07342c5875f2fe50c2e7b980ad00d63e1c73e8f330d9a0c220e6c06b2efe136c27d80fd1ae603cc7a380ad039a0baca2193ce86133ccc36b92c4844f0db4bd641cd81fa35cc0798f4700d65dfc26d80ad283213ec19a8f8701da32c48848c5b0ac2157c7b982e706921b7c7b593611e661b3409d92c50dae1264510413b87a2127c7a882cd00e503f6056806b013a03f4bbf86cf09b604ec7a383570696506462d413b81fa01acbbf80ad013a1b3c09d875f1be104ee1b780ad013a01ac07e977f0d9e136c09d93770eea37c209dd3c128a624b207ec0ad00c604ec07e8f51039a5214a47858706123d1c11382f323ea15ec799842b1eb9089ea428587013a1b3c1134309815a52142c3809d0d9e5064113d723110d073607e8f51027602b404e81cd1e8e0d2c1a98c5b1ed60bcc18b83d11e661b5c4fa41cd866a03f47a8813b015a0274145806506de073462d836505e6089ca6583251e661b5c12c93af04d1089e113822d03b63bc473f83d5023e4dac3f68bbe839b0cd407e8f5100c601941ad8f6b07a25f349b540fd827602b404e828b00d603b40e680fd1e8e0c2444340fd813a0b3407e830b2bde0dfc18f8336861715842a880c529820e8207ec6e50aa203f20e6c13b015a03b40e6830b0ede0c44af58337861a12a2188c09d06960e0c62d430b839a0b34056806b1f0e019407697ad2b020e94179831f061a03147998335299a09644a082991ee6207c17cc8132ae1073609d80ad013a0a2c03580ed1e8e0be47b5830b06225214a4786cf29a215c40ed822d1ef23bc473f811f09aa3e0c0bf801b059207347994311827602b40358f8700ca0cd43e382f306223ccc12c8299103e1f0440995711ee50c461ad93b7125a3de404e912d152e533411685c51cfe3e0c3058c0e86173d1c056809d00d60c260e68f33225a1dd217ccf47015a0274145806b0896308c0e68f3305920b44b6691a522123e52168c09d225a521436784a90b0e0c44b91413b815a1c8c39584a90ebe221a085c4fb274903eeaab8f72815b02b4085806b19e2163c07d8f7f1be204ec79f977f110d04ee4ff8cf1075e163a085ccf101f63dfc2c789ff00d60e0c39f87692ad253342c685b906120c2c1528f331eba05dc09d806b1f0e019c032977f2f7a5b6437d40ad99e203ec7bf858f13fe03b405687250e5202a42c38af701ce3cfc19a83531ed6042c1c384db19e203ec7bf89ff00d63e1c03380651ef25dfc37d88d9103a4fa414e825704b20f441eb8f331ea239fc27c9572821733c42c780ad01f63dfc2c3872513fe1ca457b8f3f00d637c42e08b2d2c4e4ef47bc977f0a6615342a78f8306d63dcc7c285df2f9e375c2ff860b004239fa056ccf101f63dfc2c789ff00d603b4056810b01fa0e8455989331be20b341638f3f1ea23cccbbf825905a20f441ea8f6b1cfe27641168bdc85a3018c03297cd053503f62da80fc821702b467880fb1efe163c4ff871d15a6510c085813bae423cfa085c06b1f0e27fc67880fb1efe163ca2194a50ae23de403380652efe042c37d88d910fa534c2688f73091e51e2085ccf101f63dfc4ff858f288652942dc8571014e1da40358f8700ce019407686cb0dee236443e94d309a23dcc24780ff097a0b1c38185652eb204ec1f695e6815b33c407d8f7f0b1e27fc0358f8700ce0194076833506a60d3c1ab834b29823dac79f94431be23de4bbf80ad239642bc5be836b0ae23dcc3ea94d30d965fb444140ad99e2163c07d8f7f1be23de44ff806b1f0e14ccaa7855d0e863dcc7c28491015a141c7c185df0d1221e441293e904ae0964bcd8f32815b33c42c780fb1efe37c47bc849100d65dfc4ff8f8700ca)))) (q (q (ReplayFast.packedGroup 6 0x55fa134c36b2e8d07d62e7890314b622dc1338431150207d212cc1850d061014432862a844f11045628bad1cea2fea0fcc53d1a0e41520fad0e7154907360638cea8393115c0c297dc838f05246ed4191862e212a0bbc1bd038a180209dc74b018a10f40ea81d704a2121c12984d3213e4c042b6850100e609ec13e8133095e050a099c02f02721302086c2771e3903f622395ee81f712e430040cd832257fa05fc0c52d9502b623680be809b40bc73d804d1abd01ae0fa81f91a91019e6ca906303fe3aaa031c85307d5017ea47834b27020e0c2564043815a017c02194731ee5010e05680631e8e03cc6b980cd00ce02f407680e70b26161c8fa8f330d9e3de4062805f00d63e1c3668043127a4fbc7c185df0bc61f6a021c0ad00ce02f406680631e8e03cc6b980ed01ce164c2c391f51e6601ac7c386cd05e6010c79f806510f203f440c82c30dae09ba031c067015a031402f806b1f0e018c0768317063e0c3479997771ef203ec0db949503923bc4a398f831be63dcc08d85e30d9a316207ec06510f2206407e40fb80863cfc1608067015a0314066806b01da03ec7b9850127ce0a8207dc067015a03340218f3f05820c6c7ae83171e660bcc0358f8700ca1b34150825704d6205443483110dae108a066c06705be017c0218f3f015a01ac7c380ed018a03ec18d8327088606d4190843d1e8e3ccc0798d7306ba0d7ca6580e1047215ecaf88ccb019a584c36b8b3881f7019c05680c505e6010c79f806b1f0e018c0328f5d021a06dc0d78f851be604ec7a38317063e0d447999197019a0ef413788170fc204cc2ec85e501f504ee09d80ad021a06bc6f981b71f0a3d7403380c505be0cd4179806300ca03cc6b99381299649a44ab83251e660ef40bb81330bb21794b1a8f7282ef1f8441e8374827702b403380c500be04ec056810d035e37cc0db8f5d00ce031417980431e7e01ac7c3806300ca0b041a78317063e0d341a88f33232e08f406683bd13d209bcaf29396821b010c79f810d02ee0d3c1a6823a82ef043403380ad018a017c09dcf4701e635cc07085c0821b3bc47ae80ad00ce439c16f805f00863cfc0358f87021a3d1c0798d7306ba4e04a6592691ed643a44ab832528e60ffc7998f730d9a2f6a086c06721ce010c79f834f069a0dfc6a78a6a80cf017c0218f3f015a019c6b980f31e8e0b044258351068e4edc2e080671ae603cc7a380431e7e02b402f82c110960d441a394bd0e5e53f427d93ce80cf010c79f80ad26ee1f64b7b84a880bf010c79f80ad01da017c7a380f31ae602740338cb10fb23df2033c73f015a017c7a380f31ae6019c254805f00d65e32033c10d1e66019c05680c50e7e0bcc02f8f4701e635cc0218f3f00d63e1c031806506b2514c19580cd038e06d41378df31de2205c3f09610821b019c02f8f4701e635cc05680c50ace0bcc0218f3f00ca03b41688321066a0d740708f5d1ed60dd441d88390fbe219c20f83ff1de255e40d78e7f074e37ca033c05f1e8e03cc6b980ad00d6019ca3582d080cf0ec402f8f4701e635cc05680c50ace1cfc0218f3f00d603b479986d70586019c869834102ee3d7418981b509520d7411c40678b721404a42961306ba5664a8081b5199608e202fc0431e7e02b40358f8700ce0194160876900be0bcc1c18317018a506479980cd0dfa236c40980fd84d6095c15040cd8d961b34afe8f7280bf1dbc3b494df2e42316a021c0ad00d63e1c033806501da03f46b980f31e8e017c1138f3300861dbc3b494df019a3dac08691091ee61b3437e88db102652ac36b84772bd50436086806b1f0e03f46b980f31e8e010c056805f044e3ccc12c806700ca0bcc186831b12d23d740bb82691036238437d89312efd04360358f8701fa35cc0798f47008602b43b7876929be017c1138f3300ce019427d85bd0a025dfcaf78f730df60bcc17c88da819b02b407e8d7301e63d1c021876f0ed2537c066806b00be089c7998f8701da0cfc09d84fb0b7a1404bbf95ef1ee635143668b188087033403580ad01fa35cc0798f4700be089c79982591f0e03b40218f6b067e04ec27d8501147a3de47b982f30219010e03580ad01fa35cc0798f4700be089c7998259264a3d7407680431ea20ecc03281cd05e609a4409885300c60faa0e6c0fd1ae603cc7a380ad00be4c947ae806b044e3ccc07680431ea20ecc7c3806300ca28f41f58853102652ac36586cd10d63dca066c06b015a03f46b980f31e8e017c1138f3304b23e1c031806501da073419f8f6b019a4c947ae80431ea20ecc14c839f07ca2144429836b103a204c14d94ab2efe1b2c3668763235a156c7b9429981fa35cc0798f47015a017c0e6833f1ed603349928f5d00d6089c79980ed00863d441d9825900c60bcc1f34043859a010a066c0fd1ae6073406680f31e8e02b40358f8700263de414c830d12610a660358f8701fa35cc0798f47015a1dbc3b494df00be089c79991091ee61b8c3668040844f0c5c16394c7297a212c37294430ede156c77741cd80be03f46b980f31e8e02b407681cd044e0c5c33e4227839a017c07e8d7301e63d1c056806b1f0e3ccc4e6881f1026089c7b986cd2ae252ac1798b630dad089e79989cd104e221440f8813039a017c07e8d7301e63d1c05680ed0ab61404113831f16c6560c3658308844f) (ReplayFast.packedGroup 6 0xdac30c85c722f2307a144c25b06d659dc60c42698cbe59ccb5e826884ef1cdc426426b89765fe2134c36b002a2cf212dc65922fa1e7400a879684b319bc36d422788be2baa0fac019073107364e08469036b4e64b8e8f6a834717343c397d281370dac59e407d88e21212036c1952935005600a81a3013601b432c90d714325dea036c36b00da110433c80150346026c03e86592b524af40fa84c3039a06d42e382270c9a422c859841d2fd1089e04d86592e3e317a0e6c36b00da110433c801501361964b8f92bd21ce588c11341b586d6110433c86592e3e06ac0da81cd19d6171a0e6ca21220a4fba03ec6592b521d1c8c695ad0a464a240da807d0ca9026e93b81f503460dac0368441013626dc4d98c19182a19e46198ba72d72305a04dc1f503460dac0368441002a439c1d8868304b2307c5f682670c92296c603865f01363f341438289006200a404284bf0b96073212cc36b00da110434181f5034630ccb8f91c10c8a197c20d825917460a345d441f583460dac8738ac104b62afc5628c332e3e197c33081f484b70dac87386592e3e2b120d1c36b21ce0ec41618ac503460ec4161825b06d6306495e8bac84b70dac03684410cf20ec4161845704ed068e3a091db06d601b422083b10586301c2a1829c8137023430e826905123f2c79986b11f9901b600a806d2796068c036865f06d65c7c60c406d802a068c1b5806d18162ffc32c964316965c7c2e38c31146a170432690c680db026c0d183ab07620dac338825b0cc219642e38a030b9a186460c976f058601b212dd71f002a068c338836b24ee171c12d826b16963062135c36b17861704863864d17e1096eb998c0683470dac87381a30cbe5c7c56281a30cbe5c7c04d88870d8a5c7c1b5841d05b230442e8825b06d65afa12dc789106a2dda0d1c36b04b6301c12d809b06d649dc0d18bec84b7026c1d583fd2e3e1984135825b03eb439c1b58ab7157619ac0fa426bae3e19841d882c306d62fa4335806c84b71e24361809b05b2470420d971f0cc20dac98885c7106a1ebc5b7409b8762096c135866b0136603c1d8825b04d619ac04d82c3058109ae1b5829117520b0c5d6425b85a219ac12d836b04d60a345d1865f05990a361b5826714b60b7a135c25b04ce0a3465d425ba1ce0dac1354015a1ce0dac00a825b04d72abc6198ac484b709ac14c801504b60b4216fd27717410b461b58291174e1964166d71f17590a461b592bd1866306212dc6650136099c3c486c304b60ea4090828d24ee0a4495c8cbb06d62e92148c36b17425a2c580428d86d6296c93b8bed18662e8212dc36b16be463c65d8a5b16d504863ac82d704ce1cd436183a908b61e9c3148911121e2454916970d1192484c2189343266643ac24993310bae13c425288730a360a4412d409b86d62ea495e8435032658748c78c15008232ec582908717d1005693b83fd05321994873836b002a2b0455b8ac52e3e5af432c8abb03ea2afa00ac3ab053219941b5801517d2307c036c36b2e3e5af432c8c1d18063054362854b116e240a00ac41d05b20eac13581db0cca0dac3c4873504ce00542f789e700da231c414884326660c1c930974f007a0f0437986f5085a059441d82df0f7e3d1422880472a7d01b64f3875104ce1cd43c486c3083a0b641d588cf21fa1ee44068bdf2b1e101c24981210c4e026c0c487f70ff621543d6883f0f860a34166882b10f62114999803d07821bcc0b2806d229d0b36183842d24c10056135836b17d6099c3c486c3083a0b641d580150eb20b4422882cd108e203c01e83c1023a059416f882b10f64ccc99082bd02624fb41f442df84ce1cd4930974f24390b361338735245a20b4166933285a3099c39a841d05b25e9ca068861245a20b4166d0eb24c25d3c25082bb2985005639a86c3083a0b6400a940d10c248b441687ab1191005639a86c3083a0b641d581db08a2115416690fd0f72101c28b85150a260b7c08d81890fee215400a894513560ae416840158756107416c90fd080e076c08d81890fee21541338015077e0af4168c16507d100560ed811b03121fdc41087f9006e0aec9b582d10f86015c00a42df84ce1cd43c483c121da211c29a96ba85a3076c08d818925421fea166c2670e6a1e24414884324c25d3c01e83c102ca487214cc3b105320a74161d71f0cc20a6a160c36b17590a761b5980f17590a661d882990c461a34160836b110e30443a886c507560a7416c92770b8e145439b8a5283470ff41b581a313490b0637f91ab05350a76873836b157a4a3455d878b15861b141b590e7257249dc55b4299853249dc2e34299876214cc14c829ba1ce0dacb8f86ff2462197c75992c10a06404214cc36b2cf23062137c3ab08ae100a135c36b088209bc13582991722285214cc36b21ce11041378ac50cca2eb499d8277ac8a474c48a896284d70dac87383b1088209bc56289c7183e1b0c3c4873504ce09dc14c8bad26760eac20e82d92c8a5e9c430885f04d648b44168845106a43ac930974f007a0f0408e85dd09e20aec1f193de85330dac22090e7257a10d48c78b9128ae30645f682870c9228ec7de427786d611ac95e869084df5c7c32c869084d7099c39a878905b210741d5886110be48b4416884521d64984ba7803d078213c415c923284bf10eca7c8c4704be)) (q (ReplayFast.packedGroup 6 0x1a4451c8335034e06fc0dd95b3126a40847809035205233fc751853f0cce07c4b1b85631b1e07ac13581410e7a1da23eac69114720cd4ad9893505721f646888f0b1d761f5404a83d52a5e3fd468089868fb30ae419a8a390d2224d43ec8ce51e423c4c07c82fd0a7e3bea3ecc69114720cd4ad987d919ba34943ed89871a0233ec1ea85310b5206142c947dbab6628e43488cdd126a0a440a084b90fb64cac35a86f48fb724143b483d5065233ec165947c8fb30bf404a952e8fab3444785908b208e408483b8ebb01f214fca81815f2ca61f2a3e4c5071f3e33ac1d2426187e212120ffd55b06525d04a3b95a70a120982012c1ff00491f1e17492da8f8724d432d47c1845a053a3dcc17912851ed637c891b11ae1e523d7c103075a11223d6cd411b551eae2358bc508dd1e862dc8afe8f3b4c6c9748f0a8f2f00a401690168eff128c9b2477781860d641a0884906ad005600a921685e300541784749802a1d22104c01504111da600a8a1083ef00540fb4505802a1412126c0150499114e00a84528ec700547c54753802a5d823a3c015137d1d1600a919a8e830054c0a473b802a50ca386c015190d185600a86148e030054aea46f7802a5a5237ac0152e511bce00a8f0c8dcb005490146b5802a1ad2371c01518851b7600a92348db7005480346d7802a4de2367c0151cb91ac600a8f088d3700546f4468f802a5472344c0152b091a0e00a95888cff00547ab467d802a5572337c01529250c6600a83188ccf0054be84663802a4cda330c0152441197e00a93708cb3005492e4655802a494a323c01524ad189e00a92148bff005490645f1802a249a2f7c0151245177e00a8c208baf005450545cf802a287a2e5c01513f5172600a8ac68b8f00545f745c5802a273a2e0c015173916ce00a8b788b5300545b44593802a2e4a2c7c0151719162e00a8b168af7005458f4565802a2c222b0c01515cd157600a8a868aab005458a4551802a2ef22a6c0151891152e00a8a7a8a8700545a4453d802a28fa298c01514a9149600a8bce8a3700545974517802a266a289c015151513e600a8bd489b7005463744d5802a31f2268c01516b9130e00a8a828983005458944bd802a309225dc01515e512b600a8b808953005452f44a7802a2a42252c015175d128600a8c4e893f00545fe4497802a2a4a249c015161d124600a8c72891f00546094481802a31d2224c015173d111600a8c84886b0054628442d802a2c82215c0151895108e00a8c7e883f005460d4407802a288a202c01508910fb600a8b2a87cf005452443e5802a2d421ebc01516a90f4600a8aa2877f00545ad43bd802a2cfa1d7c0150cc50e9e00a8c28874b005461f439f802a2c2a1ccc01514e50e5600a8c3686fb00545bf4375802a2d1a1b8c01517690db600a8c3c86d700545644369802a2a6a1afc01515b10d6600a8ad486af00545654351802a28b21a5c01515690d0600a8ade867f0054570433d802a31e219bc015151d0c9e00a8b1a864b00546264321802a30e2189c01516b10c4600a8c70861b00545ed430b802a320a184c015170d0be600a8c6285ef005463442df802a2d32168c01515a10b3600a8bc8858700544fb42c1a1f65ec42e141e3999e0b040f187b4858333740ee8ce4856f03e491241fba3621062081c01517c102764e0859680bf353c36c81db2b66073c0e9948f2af6017c98a8489275a0d2c2aa405f802a353c0ed86d92b66073ca4795d703a607ec61381032af60274a47805f056e0b9c2aa91a5018e3404b6f42b780be040cabd809d291e0adc1ac8555018e159c39f95930eed0ade00a948f2d9a56c49bc41fb856e0b040f781fb1dcd0b067a981e31e0d0ade8388f0b03c23d72009d0d1002642fa14ec09301de1f2405a415182a24a9436c42758c8e380a131c0152ba504363788752818700545564043802a3022004c75f0e7a0ba48ce80090ee6158c3bc8a79018636e438096f30086105c29881a904c6024491894108087158c0e08e0522461a4c39e87730f1a2882004c73d0ebe0ba48918e050b7a16fc9db800908ce2a5c3498a7704ea010c206810d03a256cc5668440821b10342df92432f3206f400a85ff1c0a29dc34984411cba586a021c01505d21d7c19a8417007604340219727034e5004b1881590bfe48c43ca87b70172261c9fd903520c63944323867f239d010e00a81d90ebe1104918829b136a5774aef87b7027e02e43bf93fa80130ba43af93b70b7a1cf48ce85252246381420c92a71b720ba43af91eb0d1e252cae1836914ee25c43b88159035623d40d89459088259d435b804319e23e1c7b98df31e660adc004429b8ebe246c4b88774853308a4bd74291802a4884b1b93fa851b00545088c3b15410a2648d970484d31d1455e425b8e7a25fa04dcc27002b026c873836b002a2a74b3b8ac48137096c04d801506d609a45999677180d09a61b5865f2e3e304212dd27704d20a2439d967104b60dac00a8b36851309a412d836b183109a6134809b2cee0dac6084269802a171c4d2836b04d22ce4161980f14b909a62e796c5116e227445c88d5111a19ac3248787094601c4b0782f712da17c208dc11b124a04c204dd27704b60dac00a8289166e199c1348b330c322cc48bc8b39002a0a6c04d4289acee09a41b58c07088a443c14486672316) (q (ReplayFast.packedGroup 6 0xf9c0568793028909e61f88424815b02b40eec00f09e902b62ae8671030214c41d482790a7a077402784f50eb21e9c48792132e221dec1e9861f028a0f7c1fb805d07b2006c2dd828b0d2a02b21e9cdb515ae122a13cc4f50aba19c40c092d707ce0ba40ee804f001e5f5cc008d1d2e221dec13c833722920d444b2971a83bb013c0c092fd0aba14c41fe845b0a7a198c17483e709ea003cbeb875f30023474b88877b04f25c1419b914906a25c4c06d896504ce19c402e8fad07a63a320c0c1810f22013a0c0c4a90a621144242841b0aba19c40c083512b1e474c48a8949094d013e027853108a2116c254853d03ba4b5213cc00f23490776027853108a210a4254404f83ba14c43ca83f107ce0ea4253804f098615740d8c6710eb64a12027c3e70aba19c44a4890f121a45dc00b85130ba24a2c218804f0731005e32986012dd206c400b41dd83ba1c2427a41dd8a62129c3a881dd0f2a1bc426c894912222354376826304f20f9c21c8ae5078e04f41658073089a47ea13cc4a703ba15743ca84d91292243c1d482790a26174490883370dfe13d213cc1dd0aba0ea4253879509b22524487875b09861bc448888d52386152c3a886ed04c61d8437584c705162434877922d09de09e424b865114f20cdc999835084f31d842c8863523721ecc38b96b504f118d631a86010c5f069c32d44ef8a521d84a118d05251243fc8c493f72f761dac54b44d98ce215720eec78f03b909e61a8940d095107762ae849700ba0fe4253877d0b7e16ec33883990a96252444c88fa83a70b6431e404fa5020cda00fc3f1090a1194163805300c2241427a835506fe34042268c652b6658fc5668d55003e0f549ff81d3134e013c26c827909fa13ba027c2830062013c3ca973b0d2a1d8caa4404faf2e013a0e9c1db179611c41c284770c8a074c09e80612b89007e373862f03ba007a373ce6b1cb2077c69b46e197a64c9c6ab4667a20a199a34fc69f1d811b2676d90a303ce3e12350c9850ecd089611285572cae0eba2bbc6532dd112c60cf92de872f0e5c8fc43398f760adc40988de8607067c1d7421180a62ec20c6c303031903ce2b8824b096209240bd90d311de0b2404d924d0552023c4e496b320e65c6435087392ff60ce407990371fae409c1088fa0867335ec6c38dbf1b5208463668041064e0a5418540f38496076c07985650dce0ce42bb82111f2e3bf4800936d132e13fe27886c889630924125817b0b4212c427f808f0dc113fe27f86e1aaca026a27fc0530136014cab685a109fe558c3b940e597ba0392354c2fb297501aeb0d806b0d51199e960839c83471b0c0d1463d88a227b48ad46258cd619c426d459784ce21ec422933321d600f41e082bd09e22eda28ac5152399158e19c8d4a884b1094242405180a21adc2554499889a122a1d1cea11a7e3354745829c866310cc19442919e9e0e8cbc74091885e0242144c7371e8109ce233942c84bb003c2328a2a843f003ca7c40cf8e0e09cc37040118022094c04d8011022604443c6877a80ab120406783a4803b3b4466d8ec6802300740088ad703d6087c0d3963100aa09741488289004208fa148c4fd0a1655b42d197b301350a260088ad70a1607ac10f81bf2c621a3404d97b32a590976008821f037e24d40dd81a72c62087456b84fd0a1607ac2b1809b0b8e18f48a28c4519d5007610f817500221f6404d40118c3a05d410f8139028217640dd81a7037e06f4b188055126a004404d92311236054c583825d008a3b7424c896912e2104c00e425d8df25accbc694a9230a10542b880e10b1a1b5c4e0906b20e241bc757906925ce342a008c175126a015410f81bd037e069c0dd8141027225cc3c8878d0826026cb18821d0c3a48c400880451dba25a44b8801d8dae2704704801d008100460ed86f92d665e34772957d2952461492889c10dae26742cb825d00210a1e9648452843f06f402a8791090907c651c87c880ab06f449a82912c62087c10d81bf0376199c143892100aa05040f592c111ce07c499595a083e3084410d821f2f320e7419a81f12f6654aa0f8c5630cc231147908d251db636f467581f080ab0a1c4908667052206fcb1882110436087c49a805524620a2496083870c7a04e42348331249a043c35892550bbd0cc61918713082d0a261489631050e087c10d8667051205d40dd81bf00e6239c1ce84b91f3e119c0a186d7005a1e6433091e080ab24d40ba8045058e0152144c92102ea06ec49a896907220a241988055a462187402a42898a0e5e3a143c2912c6206fc33387d50376084410d821f2f3224d414488e725821c2c91881410fb6189423393f3050e0a9c3c882d28fb71c2c3ae95a68c4b24d4918875d0ae2076c36b81270fb631ac5378a2f04ce11a49c282871f6e3a2477c8d790c4a26ea3edcd11211641dcaaf8d9e851305d40df8667037624d41448d932dfa1be2144c1750cce1be414494e88fb307ac37c47d58422087ca9596dd0e4a1ca4b928ad68ccf026c148c93502ea014c23c824b037606fc0d38291236e4b3c51c8691041e034c3e480730c42050433382cb130e0cfa333d3f3082e0a9c39382d328aa0a1a069c05301a50a4612581a7037e5ba41258471066a069c0df81bb08f2014c51c86910cce1f548238d091e0a418c17e80950522506c15484b88ccf) (ReplayFast.packedGroup 6 0x15410681ad049606a40c180a708ea112c00880530f22090400680012102025c74f8ea51d723a446e68cd31d622f044d0804901f21eec4e592670fba215c1e785db07d60eec47b87ff10be100c0578093040a12a2057ccd301f2012475887bf0f963ae400080b7016a150429b82f50f8a0cec9514097801a01540d6817d0352060c23a82530022014c3c88097024e404c70c8ce31fba03e4156814d2752592c3f084e30f9a1884039979f207e139c27284eb208240f482486d305962df40578fa4829b00443c88e190bb2179456b85032079049e0be879100a6004423a81a9035a01540068097041a26840938fd324e2384c15783e910a61f742f993a9029a406a093c01108ea083400689a102fa1e4402981a9035a015404b82530572049c1f483d51c1633dca8980f9220e0604b2584e30c4201cc1658ff72f3e13ac7f641818022382c2ec85e515ae140c7f5412782fa1e44029801108ea06a40d68055001a025c42987dd024e33142f993a9029a3432093c8530fba482442b804708ea094c008817d1396138c31080730bb24ea4bcf8e2f09ce13942758e311c5a38e436982cb16fa37ec057c53314fd025e02390811fe6407c71a8d0f208a0abc1ea815b01f20fa4933885309c61f74057400d8022094c1cc824b02fa06a40c180a708ea014c1208097001902be31085d92751025e253891b2f1a5cd4198400d80aa08340d6824b0352094c0298791001a3aac7478e9d19a20ab4baa80f905fa013c69d94d1066a0dcc33c88391d5a4824ab38fe71d510036008825307320154106824b0352060c22580530f2209040578dc91b8e3304a41975501f20bf4693804f29a2081419a87fd06e654bc877883b1072003404b882110ce0a5c2278420815f094c1da80af0bb212e4154944c815f08340d6817d0352094c02981eb15ae1be42818f9f168a0cdc00e4063a746018a02ac20d035a092c0be81a90306029c23a844b04a600440298241015e0d740c08399024e07ac56b86f91f3e34041948769120a015427a41278516176425c82a9057e0a7c19487990cca0cc4093804f040e15fc2e08491029244ca103c3291292244448988d510021bbc47c820709d6592c9b986b48663141437a828d0ea2200c169c52506b210741f2428d8afe0efc20e83408303029c1258f23015e28e4348825302fa06b40d484750022014c3c883990302187425c82bf0c0a068c97d829a8347261c194828c8303092c51c8691035a05f40d4825300a6068a057c24b08e2029e23a824b04a60044029879102fa579c2308301014e4e9c153802927e6038c0d481ad015e0cc40c081a383d62b5c37c85030f9106062ec82a70052038c25c82a90302405470b944d2041060615493a7130e4e9c0d183d0814f092c23a846104a60604a6880e3014e105a0d1c7a9053a1cc2057c24b26ae11d400886910d2a608c0cf92c90a522b5c0e193f3249e02bc7374181849611d418093570f220044af3805303460824348819f07a6034c0c04209a02a385c75190211fb218cc1da93e28347092c23a830126ae118412980530f2205f430b81a30d22082421684bb01a61be40d685ab0ae61a3c920866e8413014c23a824b03461a442d2830108c20044129817d04820b4cb0384a701a6246c37c8183035206b4b5981eb2f3e5c642618209009d130e027877702920bf48d1854c894f13d44828425829212020d1c24b08ea067c964943d01a6068a169c24b08ea0c049ab84250d22067c1e980d305a62412212c5631d350f4e3c880112bce014cc11819f25924b040e193f320f10b4e12593570f220044af3847504a6014c0be83d305a64b04c118a3885a7092c9ab87910022579c23a825300a605f41e992c105a6608c369869109a23a1c6ed43d380e65c4426888871d0e0a546e343998f2211d41e443518f223bd21a2d74514b21cc40f98a8c867318245194337931214fc29c8cd8815b044c05643078bbe123c5cd849e85ff0b242ce42d793d61b5a131c0f905fa00d419c41a3972213d20c0cdf709a102b608881051275013e27a81a306a2060402780ad08960f4c29e875905ae0c1c3d3891105fe098c8a9430788e20c06332869d14710bfe0d18351015a013c1e9853d05ae1d64238800f089648b418082ff060e0cdc36188c9068a152c9208399127e5c3426198230a250d16af6851907325dc4289430791aa455429e87590a621bfc39c84a704c641cc3628c61068a152c2bc88c8860323548aa81a306a202b402783d30a7a0b5c3ac8531001e06041d8844b00020c1c19b86ff11821ce4918843b094e098c839803928b231841a2854b19ee15e418090d4860f0604000882d245a068c1a880ad009e0f4c29e82d70eb211c4999873521d60c1c37888c90a6a0e648d5854b2c324bac28943d38a620ea41a8844b0bde17c419a84612fae12a433f833705b2563cbd382670e6a218442f922d105a211487592612e9e00f427882bb07c64a8a0d1c4f5094e0604056855d03460e64b4096390e89068e2258671129224348bb891110b64a2c47d85130a9614a446190c28303013c056843d0aba106c2f8835109ea14c41d4927908c25f5c254833705b2563c36182670e6a1e24430885f106a20b40d185d52e9e165a027c3e7009e060427a82798872003cb888ad72825060621c8ced009d02b6027818104f2))))) (q (q (q (ReplayFast.packedGroup 6 0x400c001800500ae0164805805122a2383c2f1826c808f01240238f3f00064bf4c0b4047800e000c0f89660800f01240258081200a163409180e1008e001c2f8404780921afc80440078246040400380e1024e011c064820b1002109c2eb41278a2e115c2f84123809202040918ffd000e04b2091c003045a001c2384081800602041ae81228103001c09380e100060854025812d212a3dac2c6909b01021aec8504127829a012c0938f15212a012c00193571ef207842f84127800650b489e92fd0f29001e00382e9029a106400384610b89001e0c08003034a048c00384751d05048e116812301c600a41534123810a020c150802d0f81001e00181a5045a523c0c0814d0092012c8028cfb0b3616342ca8127010a020c0838fd9285a012477f8003000e3f940a7802d0246383c0e386a91f31071e187929f0501049e02490091e7e000c11680e3004e487c09341a587fa05340018049034a071c7fe8eff1e7e068e02b805903c2068a0d2c105042a06920f8c02725e1071e0a69767054d068e8a191b5048906060d1814d0006071c0c0822d08250606001891900be0604001804906ba56cc96f8e0f1fea259c13983b51fc9071e0d18e830005068e0a68003233e068c1258105034b4bc401380e283470534209919f000608b40c0d48f2b66073a0a6c003029708848c4410180060404110937e825b253c096845512f104b622d894e807300e424541278d76402a080d1892845037ebf096e2819f092c231800f091102de14881071e9d02be1de85c904ce177a04bc441032a107a043c43909a100e6007843d067e00e4332841b0852040c2248233110d01e63b985012a8d0146bd086028073003c01c805108e6014c97e81b50852289a028c03908e6014c27a86d909ea129c02886791cfd014635b86ab03723b6a01cc47d08e6014c21e8051047a08e4007893300721122028c05300a24d4c0a54055a6061a82028c43d08e6014c11d805502e61b4400780511e1d01560298473047611f402a8153004200b403c8499109e0b1c736842909a21b9498e86ab020101e603c805308e608ec23e808d147a018407086d10a16140c0438c4508fa014c21c957f012e1342043c47d00a6190c39284391cfa13440438097a4921afc5428a7c810f1aac6f7407986fe021c2234055820e014c1c580792e021d742dc981880a30384559403983720142011c24b02fa00e43108023035615dc51c81c500221e44129979f20a6070403982a90bb2003402992fd0006015448d8097209e390c8128d17214a4d3c84a80f920e9025e1258a390356070421c8429087a0714029824d0ebe5f5cb8281a5012e013cb8383450db5025e2b783ec80ab05f401c86210046094c006824b25fa06ac2bb8a39038a00443c8979f20a610e4214805500e6014c9f79791012e0b2c09340978252181404b96411d7a257406f89fc812f1564aa794cd0ec2093473d84f480ab00343c88055038a121202ac17d00a6094c01c86f900e61884006824b00221e4402a80971472033c057836306a2008c214812c815f02dc15380cf0496004401c817d0c42094c0398055012e28e4006879125fa02ba067c24b002200e40be862104a601cc02a80971472014c37c800d0f22055406780e32fbe10a421c824d025a0532067c24b001a00e4129817d00e6055405b80110c42015404b8a3900a61be43c8979f019e54cc9c092cf03ae10e40968a27029b5eec482412d857e049e5138101ae8a1342067d34d0ec2167c9e2802f0e5a18141b288e5245502de129817d007201cc006824b00a600a405b966101c60a7c17396c8816f1e4402982530496003401c817d00e61be4016814f055202dc15f84850852070451384a7074502de129817d007201cc00680532f4a1e44125802d029e00443108055012e28e4057c053090a06ac126839a814f1c9c3919650812f546c3cc863b0e4a033a02ac00d04961e4402a9052807300343c8803900ab06ac2424039801a1e44242817d00a6094c28386f90a06092c0e281c120a65ba40f840238f221214006c001049600340118a39284629d2006c01104a60e6400080a70496014c0be86910aee07ac37c800c8047015400882530732029c23a80530f2205f48238e27202a00dc0118073245212e4271850b0a0e5c4482c8fcf20be13443b4804b05ee0404179812d06f5008e02a879100023c1402990150022389c23a9047014e092c129817d011a4b042ec92fd1d5a4ea43f087cd12a634240e1802312361be4238860528d600e202ac01104a60e6400080a708ea092c029879102fa015431080730bb20aa42bb86911472025c48d86f926ae11c419a875f28d65f5cb8296fd11fa075c2fa80af130e169c0618359289a071c37a40af85520afc7f1820904ae02bc50b8e0f28a23fd2057ce6719ba5d4c75d4097849600040be80550c4215dc51c869104a601cc15480110732029c23a80530f22134401181c30bea197466393ef1a42068c15f83a526ae11c448285af0006082419a83e31de5008e008800102fa188401180971dda156c30240978f2205f4129862100225e7c000802307321344125857714721a440398475110e535404b82bf0666129c76f409784ea1acc602405580220e64053824b00a61874b88800d89ea120417b85cd09a21e2c44386c50ce61c3495d81028003) (ReplayFast.packedGroup 6 0x24342188087020611443d7824b2e5a108c2e8863119ae060c63d84d080b71174240868703b6016c03d890f12c501ee453807a80b7026c955805a80df117487a88030ffa1c64ace405b88ba1204343814903b6173c20384d10752020417b88870e1a2524487890d2426229c87783db238a29841f183e101360a4c216805b2392040c03780170306185c22788030f3e184c16e82430ba61754265890681030ea434385cd0f164c5c443405b8902108c5a781030d0e020426892d707e210b49a8805b1222185c46a91f7110d02062408083010210b2041c3a90d0e4d44487921314c2221a040c48108462d3c081845d0d0e05240ed809b08c210a498386911d8501ee24b890505ee4264240406f8902125c84c857705ed00fe2c487a6804f121400fc00f004e11dc225836f007e007c231846502062acc51e842d08920b6c04192cb00f6009a00fc47708e6009c00f803f147a2acc27a8053089211c4742806f00c20204b8a8620803f009c03d8027027a56cc00f80a5089213d4029844d0a1602063c28480803f02942248353069a0d542308385071213d4013847308ee1e541e484b901020f1c0108179110e120400f814903660494065869514ea3b7a065d2752a92168431c948a814b0e14013847308ee018405289b5079102961c2847700c23c3c59d808b06920d54600405facde102416c8368807f1124013847308ee0dfc225805306de2b3c01f847125625f1c9588183079256cc1d884f5085a50ec2e787590cf2027c48888d5110e0a5463092391afe0d0c27582bd019645344018480807f0dfc225836f08c6040c21682db110e0a548a986710901009e23b844b06de009c2318465001e00fc1c78393089210b408182db00be0bdc25c80838f2a1bc43aa888680bf1204268878b0b9a0f74443403f804e118c007846506de11240818769085a00fc443405b814a120202cc0f72bb9009e02c847300a6009c0e7822300b211cc0298027039e5f1c0ec808303ba5de4aee402780b2020c0ee847300a656cc02d86e10f3a0754083835322ce038c34880270ca6572483f405bab660164041800f03ba11cc23b80532f8e06ccaee811900be0b1c09181270726016c3ca84b91ad5016e029800f2f8e020c0ee84732b66577408c805f0366048c093805b0cb5049e16383a1147a48dcabf81150062137432d87c30d2a264c3c686de82470b1c02c847308ee014c1bf846106aa0d24abf948b0c72449c70a83190f2a268c6b5411980a6020c0ee84732b665f1c0d98d9d0d6e014c23b808303ba11ccad997c720da0ad40d98d9d00b2003c6738d671ce2057c08c87cb10aa10941f44119812603bca7687c31ea9017e7958d7903ca3a2202cc08303ba11cc029805f00b206bcad986e080b3046400784d100be020c0ee847308ee014c09182c7062e0164abf8b2528c2193c23083550e864bf43708f372bb9048e02f847308ee014c6f281232eda049c09683b91a5a077c6f0412d9af2077c77c41239bca41b4bb283b91d0e07946bc4119801e134402f808303ba11cc23b80530232048c0b6812d1bca1af47da412d862e55fc0168156824f3644781412380a611dc23980830f2a0b3c030907e82331b840db852e8107003c239847701060e3c1c9811902460c5c18f80bb09a20b8c20b965b222206bc13a80fb0cc1048e04181190246596c348412381060464171847308ee048c20b97c7001e077402984d105c6105c32d822301ed048e041811907260e3c2398053097237ac05d8d6b2b920c0c5c2411981060dfc2384101a8ba44e42b440f7ab1a0ed42ba4083801e1da4041800f08c22acc0ee805302aa12043488905272a10b421186bd014b1d642e8879e810711cc0ee800f258e067c5c8943c810305e4914405b8a16016a02fc353291d016e0bc844680b30b1c0c84057836e58ec1d7403980721212027c04b08ba16cc025845d08be241425d800f0ebe1c04325842928ae516c242404b809e1102024ca392c4629d2023c2e51d2d001ea478007261a515c04280830212041c107804900be4a94025805712de0a8411380472f76345c81282fd154d015e02f80a5041e515c1fe800507f60ec4208872b0e5a052c2cf804700ae0f0c83282271a2e3dac8128ec302c60bf408c4057808e0ec402f83cd130e049454c803308be52dc24a8abd1a2e409484d8ec31f7e424c0a3950709da098a025c007146e4c32024c0492619001e003804b00be1102025c007216e1104503966a800f001c469948f00be073c02b8ec31a2e3c447b590710096057407b8095023e29b40c68805100e3efc3f99209274e061ca4497bb083a0f0c1f3405780be13cc77483388097017c7618d171e223dac0ae8dc10bd501260838636808f3aec83881e71eb9001ead9896f051d001600380052d36000a002c005008e012419a81db00ae016402d8245101620f41bc4005800a000c023834f009208840ed800700ae012c8158f012efa40c4010914b1c2e5fd48144049800608540258f79000a01240458089223d01260018215000e012c7bc8005008e0d3c06b805700b63d1c19a8049058a0afc8a58f871e663dcc1bc884109fd01267a38f8f23263e1c7b98379107621dc27f8d011e65011e0039043000b17140258049200a001c8a58003008e08b47fe82151e7e088477f81db03460ffc7fa977d0092)) (q (ReplayFast.packedGroup 6 0xd423381e503be0784acf95eb042a0a3c032879113f240cc1cc9291075e1984079406583be002c02580352b3e064c11b93ad03be002c025803503ca567c0c9823701ba085423395eb051e50dc2c692f92f8a5cbc03283af01aa1e4402581df03260ebc2ec83fd089636bc07f810f016a171c26482fb01663c0408d8e1681ff123c1b58a8906bd03562fd8139133901963c88a20806b1e3c005804b08d20cd49ba81e1063200d424d8065011e05ec24094ff2d810196025972f080a1b5c0f081df0ae2245c297862f075e05ac2ec8603073212cc48580ff0d960ee43038d0104ae05fc0328f5f0d4a4232032c4f70c3622c445688bf0f9e1bf403282b101aa36020bfcff120f61a04844403583ca07840bf89e321a60cc4b60400b893607940f0805d03b6077cb93846b00162b349718acd0f22351c29786bd060606cc3518e7f1be6176430188af12163de2005c1db08d611bc17483352e4e08540ef83a10b1a161c9b4820308760a3c1c394370f2200d4971852f060606cc1808cc30bb227fc4c380b500160aacb47870e816b348c35e8cf0801736bc74a800b2ad6379c7d18fd923fa3a8a005c95106ee20ec41c87df241202d400581311c96394a01ace9503b639a444b81e30c864b7415d803501f228e451081cb1b5e132417d8951283a13dc04a8f1e89933f2c35e8f328987103401d426b875e198466f41698db208e4025415f82d2057c0b28e7f2b6637ca0fec69f0d8236f40fe8eda8407089c13541ef804a07bc1018d3487bb0f7434944bb887a003c25744a9833e195cc0891b1052d129e294949a850f106c3298286802b5b1c00a4187830e00520c0c1810029037e06f8014816f02dc00a407980f20052056c0ad0029033e067801484f309e400a400f801e0052148c2910029126e3d0801489331ed400a41ff83fe005223dc47b0029125e3d580148123024400a4397872e0052069c0d30029097612e801485370a6c00a40098012005224ad0730029096e12d8014891b1edc00a414f829e0052240ca0d002900ee01d801488fb143400a447798ce0052093c127002911ce3cd801488b71be400a44598e42005222ad2ad00290a9615280148317062c00a412b82560052226d78f002908c6118801481ff03fc00a444997a20052223c8d10029111657a801488832c7400a443b8ace005221ad7d7002910b68818014884b600400a4423a34a0052210c52700291026ba880148297052c00a440794f20052201d43f00290ffe9ec801487f7274c00a43eb9fd200521f4d3b100290f9ea56801487bb161400a43d39e9e00521e7d66500290f363288014828f051c00a43c3a1b200521ddd7b300290ee6bf18014843f087c00a43b58b0600521d5cfdb00290e9649d801487475b8c00a43a1aeae00521cdd63d00290e6662b8014872751ec00a4391adae00521c6c69900290e2e48e8014871347a400a4387a30a0052197c32f00290e164bb8014870725c400a437fae4a00521bdc96900290de6772801486e75c4400a436fab6e00521b2d5f500290d8e702801486ab1b4c00a4351a2fe00521a7c8c1002903de07b8014869b460400a4345975600521a1c97500290cfeb598014867724c400a43398876005219bcbc500290cce29d801486635e3400a432b92360052194d76300290c7eaa38014863351ac00a4317a6560052187d74b00290bde8d5801485eb5c1400a42e59066005216ed47700290b2eb668014858f467400a42c5a24a0052157d64900290ab6afc8014854f44c400a42a1a8a6005214fc8c300290a5eaa18014852726c400a428fa9f20052145d40b00290a06a21801484eb512400a4273a8da0052138c459002909b692c801484c748c400a4261a47e005212fd23d0029093e9268014849b490400a42458dfe0052121c38d002909063b88014847b1dbc00a423b8eda0052113c76b0029088e3b2801484431d7c00a42158eba0052107c73f0029083639e801484171ce400a42078e160052102c709002907c61c1801483cf16fc00a41e58b7600520f0c5b90029077e2da801483bb0e4400a41c7870e00520d7c5bd002906963bc801483471dd400a419d8ee600520c8c77b002906360d681a7004618020c3c429001e12242428a0d08210606acf975b01220924148416d885a1594007846308525a420b1c419263210440d58a2082bb069c3e1414f8e56097a0a6c43d09a5052e3ae9806828f003c127402584020092096c6490a29049e28384e08247008c9be4119885e0672081c01f0e0903f600f96f281ef003cbc640e3803e4d7a066c52d093500160028db081970014a9a40a59c52178204dc1db3015021e88c91f080d301a42424083887a1322040c19f0aed01ee0ca964d0ca6526c29796db03aa0334392872d0a5a187c30e8139018203f4195803304e212e2034c01f0919016e21c8260804f0eac38a40158892005402d84972436026a00ac4810206114400a83a51512108c02d849700d2244442d972f004e10d2034c1950ce2040c2288685113e10d4216809b0d16038412590e2804f23ec44340158206016c24b84810ce201a417b8619002a108c01393550869009e2288685121e229c4ed8886802b026c08184510c52092c2688087002a009ca094069813619c408184512e5a108c44389630e3601ec21a8069088901ee32e85d1121e) (q (ReplayFast.packedGroup 6 0x15411bc5f50cba016c0e085af0d7e2edc6f941c1a15a43245fb86cd1f8d068e2d581a282530c8c6dc812b0cce064c11b8249002204a40e085c30a4201dc2058280838309246dc816d032604ac14883bb082e07040e2825700b61ac42b9829c837b1e340de819103ce0a220dec373029e040c0958db9007606f40b980730656054c0168d74837b06f41b9868d1b7205b40c98237290a039c17780a9082e08e40e589352952015211cc237290a03240e886450eb2123c34d841f0b02127a0dec14f020604ac6dc803b02da091c124845b0b56185c0d1cc4517ee09a41de85b30242107a081c12b1b7200ec0c9820b04c60ce41228503037a1a3408181910472068c2f6855705162b5c15042398a0624d418f85ed2e6253a42fa81d0837b091419c820b042a125438183cc820755fc0819263005a0e020a7c12b1b7200ec0c9841908261c9c39596f7029e123415b878d047206f40e28db90256199c302803b2be6235c0b682bb00b6096c3468c45057f0ef437b9744857714cc915802f02a61ac4255829c847304ac15b844d022a36e4af982ef032608e40a9802f0576111c144c05b1b7205b4095848f0b9212f4144841e8577064cbb38db90d1a039c616423984725f5434642b78f1a0cc2095c12b1b724d02095c12b26810a860e88935144109860b6862c83ef1554945858a83a7123c945841e8393123c0d0c6190085061e330862a8303088421e80cf080e0c5c224946e82930854147412b83e210cc15093b905c60e5c212812b1a0211da01dc181085e00ea067c00f042a0dbc1368449087a0e6c02e83550719016e2e3800d06ea171c1be814900b60e5433581a10852061c067846100960e7c8ca8001121e01a490983df2f260a541b641a186fa2f941b881490cd60ea41d885d10392012c1b686c512921c6c487890d074e484c47b90ef03ed05260a2845106e1016e2e3800f001a0dd40a4820b086a091424a82f0801b003c21c941300b60d54006940482930c84007814903220f4c1c886f106aa0db43a88be50ce20aec1b5840703410526190800f02921bc41aa8205044e0adc130805d040601a41b5842917b20dc20a4c00f01ee0cfc0a4831903430e1c178414986fa0dac0a481e503c201743ca972f009619e40d0802300d1068620d842906e208cc1b6414986420dac13383b106fa0e9c33a8be503a60684125935729d2012c34a89a902923a320d0cbe5001e0cfc24482bf08962d5c968864306e2068434a41d3883610a40e98370857f2f941d8800f091222f44c3844b0d2a4b440d08370856f0ec419083a70eae19d43788355040a51bc15b836b05774ccc5ec88c706e224240a287a6856f10f4197820283ef0dd41d4837108a250341b596cf073e07dc14a83b707b10ace0cd82ef30190aae106854f0e5d0a760618b7116ea0a245b94257841a15aa11fd1830595080e21e8068840300c43cb40d38776190a000c001030e11d40694001830e11e41aa80010f2903be07783ee83e7082c25f4145885205142258412828b112c0a2916903e6064c46941f383e6064c02541f3828a112c0ed81f3256a00e20f9c1db089605140cf813a828b112c0a2844b00a611fc2408410831f063c02541ef88ba030a0d0c0f70342118c20c41ed91ae018207cc2b3053900de01b80f92fca0ada0f4c3e5099a0efa0f1c1370251063ea92802482ff012cad981b3037e2b320b3c65d061d058622282050705047eaec8f3d03d207b4659410b86e20c3425182cc81e700b41514025804a03ca082cbff17ca128c6064099891e12f424f88fb0b8d0256202915c809b074479795ee809301240b48099009601340e281bf0386197432b810502fe135c51c805304a23b0c7888de302ce409404a82fd01f24d1c5dc904f3006253411281908133012432b80490cba05a411f81db0a6601240df81c30756311478890a11c86345c08f90952296600c04c810b2135047e6228ec31e22047c0b480490386345c0df90a1297e05843f49803241208944e188b2814b0294025410f80e625f416b404982d201240258247021e3c44851823f031e078c359909a83c700447218791209e3b0c0f58507003617649d4939b0fc25eec3e68edd057e40947df945120e20704be58d16831f043c85186af214105860b094bf09d2182c913410f82d20124025824b021e588c51a404983b601240b4818f03c6008cb6941e38d5e59fa0ccc58d09f6252a0c7c1db014b05a4052804c82ff02940b4416b9216167c1a694e6814b0414025816b280605fc0e281bf03864d9cbd18f7b09ae1e541e480b9014a1b5a0bfc04b02d6500c0bf96d30d5e5c1a0b5cd6d02d6012c051820103e63c6c35c8f1e82d704140b581c51ef607d476186a71d7d0636bfd840882d7012c0b585532e0d059e66e81f31a2d02660b3809882ff199451c903314e905ae3328a392d4629d20afc4050dae41c2012c1ef004a34fc0f68e72809b1b1c026413b809628e434880f381e635c2095c20f0256116420341398f1a064208dc15f152a3d42027c44b03b6013a07fc1db14ea1a5406e80f393065cf206ec1db0d2a29d46b840d58cba031474b84af27ba04e430081d703b2063ca0140b381661974125818d027502ce21e865d018a40b409f8139010618742974065a5c2066425d4035832a0eba005c1e103ca017424d800b0096) (ReplayFast.packedGroup 6 0x4b040b989e918aa0cac1e140d9a20a4b0405380d1073a0d2441780d913d2441405380d125820e741a4844b00ae58bc0708661075e000c06c81eb0f7209040ec804d0836060c115833b01da36a47238ec71ee242d485490b301e2133a076c05b0946042c18888bb0679036688280fd25820e741a480e100ae0ebc10a80d90c422b5c21081790532013206cd10525820e74070820509fa0f0a068c0570006085410781f113820344283827281a30ebc068962f0cc21e443108ad702f20764221831507ce4244555875281a3098c19c82452626140c02283151ad5015e10a81df079a147c12681df041a4b0410a8057069a093cbc080d9018a040202bd2c1220a03b428f824d03be083407980d10b325174914847b08fa015c06282352cf657ca079c51f049a077c10a83a3155208741148667018a11f449a831d039d03b628f81df18aa0d3411783a2814f4b04053805b049a036c0758691052503ae28f81df041a085432b83eb12f60d8cbb995ce81b7077c10a83cc814f1e4496080a704160ce429982632a8224d406d85030c4205cc0258679024607d423580eb08062f2c344864d0fad03ae02587491d85036e10a8003053e4a7cad540a78a66012c33c86172c5e177c251873301b6029c14f84b10cfa123c05785cd0bd1036e252804b0f0e1b0c2478ab10b65029e1d786610d2242ca045d5370a99019e12c848e809f044c0274009809e000c0058a3904aa05d404593672f4604ac10896a70f2a08ec0048051838a5e72004c221079a1804004805b11161314675400986525444004404f8006002c9b3804f04821e52027c003001628e45f18255009e022c4a5817502de04640ac936700960144378861480a304ac30086cf03fa019c76d8e5100d633842068e112115013e12a816f035a006e2a784970149004e11081a48017001c3488003002614bc1d7801b0016088417482ab0da1002e02582b308de03ac00580fe803708341278c2f291e0eaa009c691000e28e402580030d9e123c20f81c90ba23e0c86581b90e763c7c21388ab2539001e003868d0006004c237801b009e4f0c05382e900960144566819b2bc21b4426183ff05821e52053c15702aa00bc937808b03e60b1a028c003000e1a3400d85f90da1013e2fd8a208037000c00d4013800e000c346804b001600940b480cb0f8e4a540a8808508460a8c317804f0c01002e025969b0025001e00186910016001c0538602800f002c00180070d220144053d5b30c5e05a2028d3c30c024c6404882150e5a08c40c6404f85da4c62005c0070d22002c23780db04860e92005c003000e1a44237800b0036242c1b283530b41006e30180510c5e4b72005c215048a0814195816b027e180a003c04b00061a44003801b04821e54a16800b0049006e00386910bb2012c001801b009e2b3469c800b081a18bcac68059248a15d2027c21508de05540ab82e906ce0224079401b8d22012c09d8013a312353a003c6910006116439382270f2a50b40058162800704ac0278215000603b402580f50c3e187497e869114720abc05281970336004c09d80e5000e42dc22c801b0e3a49a414780a70d62258499186c881cb0e0c0c74007855e4eb402d82150882039467581b9000e036c22d40f581da048c0768003009e03d4a58804b0d2228e415783030cc21b2207ac0ed00064bf4348816881db000c0a740e99512123a001c12b000636e4027825b0896016c073c48f010f2a2420f4013a806121c6b683a480071a4402780e703be07940f08087009604ac00180130c4219840bc817319be10348ae40138006013c0738a3903be079404385710256187c07692fd06560664005846f06ba1ac480785730025000e02780e71472077c0f281e1010e012c10a812b075e176430f85f7097217d423792fd065603a471982a9066a002c00188fd023627fc076835d033203d420682092546040c27884e52181040e83b905728a2392207ac0031cd2225c95184eb09e242aa076d2fd009603b456640e7809e085409583cd0d220abc0a5805b1472039407a8ceb075e187c237816101cd03d610a93ad2da20e92072c21502d5021e348804f015a58c2027c0a9010e187c072812b0152021c3468c45009e03d497e861d00962b3476a93811296225c0c889ff0f26046c80e846f066a0d74c0f921c81eb03b476a97f7027103b6207840d25fa187430f804b01ca0244aee80e91a7211bc11083671a0253fc4788a0f2b1903a61c1846e81cf0e0c0c8404f810e1a3405492fd0c3e012c027802501cb121ca018138809f02a497e868d014a311402595332fee013c45986bf1ed5021e054804b010e1a5c8828123019652c40b980e51a9d021e05492fd0152048c04891050d1a04ac0438197081a572407383af22b9039e054804b0d1a048c88280872526103404881972b92103c09580e70cce0dcc6da80590779039e1068221066e1e340ce955705560022043c04b04d62b3410680e906c20d7404340cb82d24a4c09d40a98f2206f4622868d0256185c6dc803b2226199c0a7861d020648dc3c680cb043608b408394a501ce02a41408055303e17d432e8b6d0381032e6dc803b025648dcbe286670bb2311406595f30c2e05b40948a010042054c08b80f501da04545a980551f3608da07ad2370cce17646228617073a0aa40d180f516a6)))) (q (q (ReplayFast.packedGroup 6 0x884076401b875e3f142e140138012091c124832b0026565c39296430e520014199808d077601849ae807904c65bf410b84e32796086c0e181bf03b607b41d88a350036068401281051d9100969c481051c91006e727900b1a4636ec76c90cf056203ba009c009048e09241958013025636e44e280a90f29004e004821b042e091c124832b000a070c0df81db07ce11a407e82210706138c6228013033a08341d785d90c3a180c8a5801b0d723b4c3068e4c8037393c8058d231b763b6486290cf0562056c67a4013838e0e0c1c296fd0a02180c1d7400b8d360122004c0050052002c0e281ad014a004c00d8111001211aa00dc005001606b400d8029014a0f4c028846a802750f4235400b8052006c02580050da2002c0098025014a26bc94a81b90366064457787930792114a009c0050016194c32b80290096004c0358acc8027006c3688ed50271002e00d86d10052001400983af0c3e1874005846b0da202940728138802700a400d804b041a013c01280a50906004c9524029a6ae006c97e86d08037001401b8029035a006c5f14029809a00dc014800500ae06bc2ab894b009605fc6a387ad0aea178c0214057809a00141d780370096015c56680ff00d70c0c2354057afee49a4321404d806e012c002865d0ca62f8c005846b004a5fdc0524037805200dc102942d0f2900de5888029009600144a5815502e252e490287950cae153c111800b0156125c6a74029a5fa500c283894b00ae001453a804b0c8a01ac01486210f225cc40ac94b90cae153c026800b27ad00a6a018653009d00160028029144229d497e8075006d013e005846a806f001406c40298052001453a8037162206443c680d0806f001453a97a30052012c01b80db17c65004a0181af009e05d44a5846b03ea18048d084551605036e1c880d10096000cb188d6d08d609d435881fc806f00140148037072218ea068c7bd0d661abc8624037a8722f8a014c005009619e400280370f3200a401691c702ae0364025808101a211ac0fa80dc81b3010c025848f093e16cc0e48e5481a3121c2f381750c0100de0028037197a01d602587490d363adc7664037806e131c36780498392123c20f867b093d0016068964317ea0344106907d000a590c01bc0430d060362002c0d12c8608340028a21048e092419586010bfa31143ca81770376008431782ff096a023c03a82dd130e0a6c2409121082e11a402440058bb20344b21820d0c3e049c0018c4501b6079c1c2832b05360aa426f84691382001485290a3212a1adc2758f6b0f22004482786051c86059457e8d17006e057c1d88e56806f0bcc1bd80372049036e30f805504920044477845b053603c2068c0d12796036c02a82470492116c62280eb0972000c00881c701e3077473680ed88d227040af40eba5ee126206dc0d101b618747b340db81a24f2c62286b109be036634d90be81a34f2406880d90b8609248828a2081b31984283850104c6311485990cb0086186408240d1a79219840688c450f79034602a824704920cac9e480550f22198402d8c450c42004486390d120c6010c27184fd0a0633cc71985b1057a0594002877f2165031e0ed98110726060c16a844e814f4c2c0c0406b80d6577c0dc8acc80d706ac0e2806a80cb019421e80a7049601ea053c00f087a06043a68023002d02560258a39030a43c203fc04b0d2a037494980a480e3083c10a826d04be0cac1524063852a5e4a02cc2d905b60da202bc04b004a52c46a7404dab1a34e415c95dd159a06dc0d989ff023e01642ba82fd00c501162388038804f280c1eb84db09f20d7c3c5865f004d00be16682df05a20be4182874680570abc12692c10d22036c075401f803a008c3c88039003a008c3c8801f085201a200fd72f0096007400f844b00461e4430b821504f2093410f820300d2016c20d864d005e16a42c783ed00561702017c679005e149428d857f075206c2017c6590c4e00bc248823306b100be2e6861111d21e2c189402b8c4e06c200ec0a72e5e085400e828f003a0854015820f06fe2b5c17980a700ae19841d7805b0006076c3c8962f005e0cd40709329089601142519055204e2d9c7b8402f938200ba022c9a5067900ae00e80a700ae19841d7805b000600ac4e081492c5e00be2ef84a308d24242015c01d014e015c1d792c1042a0384015804504c61104b00950d126a07ac017803112aa07441158454808b172433083af00b658bc02285df0946346c81382fb1f850116141913b05ce5b02015c01d014e015c88292c1018e00a417582a32d810076053801d0056007405380570cc20ebc02d80030f22199c4e094c706360ce4b178045212241347de906f09460ecc1e38312808b199c00183e68057015c88292c103e2031c015852b2e760284554401d814e015c33083af220a4b043c880d1073a03b400e82630672140caa096012a1a24d4022802b2dda01341158d0100e100760538057075e441496080d1073a03b4330879101b200741a38071895616ca00ec0d9014e015c1d79105258203441ce80ed00061e44ac8913b003a07ac3dc83cb0129007605395912276015cb1780e10cc20ebc02d8003220a4b043c881f900fe007407880f3132232d471b841f0bbe0ad403840f38426239a078c0e10f2208d400881d707961012076c0e1220a) (ReplayFast.packedGroup 6 0x1beca208130809f0bcc1d8828c80730044b9797432436003c02d873700721d5c33a8511009e112c0128221086a014444988892d2619640a390e5067e0b64036830d2dde0b32028d25b01920de2027c5ad0a2219d43ab87372436003c45a85a90f4e437448880c90afe582402882d504c211941c44039a43612b42a88451281a474c48a80390c8e00fa01cc4ad24361544228940d10be211420e83a9049610d42328325133e00e200bc549122248b41858267060a1b74c11857e8023005c0ca804f001e0044029835900b22b0402b82d12e5a5cbc036805b06ae143c19f85ad021a0d0202cc00f0416091421a84950eee0da202bc3590c32173406183a92ede4b8402d40538ce20d62028c90f2426244446a829524725e4c37883df03220cfc3ca806d2e5e5d0cb9840118496003c0ca83b1041e5cbc21e80a705ca080c03d80250b12004402d83df05ba0fe41da81ff01822ca4132845b007616ac32387a70dc62444487922d0a8a484c36e804100c60c9a027c0170b925cbc001849f091e16cc0278565109212f2027d72f041e088420381f1058a0c6411f850928de0cb4ac94017802e012c33c83b10b92596c22984a508d6232c2128564802f012c027834101860ea402581ef0cf22524487890d113a484c8778051042a10b410f805b1582014c1b4916906961ad41ac83db21b60f7c16880170aee008c0c18069083609ba029c3a914c20d62028c04b0cf207bc4a4890d21de244442d80c306ae014402d84a930220d2c0c180c700bd014647d8358809f19e406780a705ca009401f805b1222243c42d9213009e014424988fb0aa9014606780a710b6013c33b84ad075229842a6404f8af619dc250404d855a016a024c3f5027a110c1e24047841a195cb1681a925c100ee131800f087a087c1a285ed079d00a6110820d005206bc13940378d1a000a009c45f002500ce0198550806b162c4f3835e8067150cb2283568063188c330818703060ebc04d402d895a163c28c857d099a1702012c1450dc9008633585a904c20d2c18681210a35005631380590801004e0a284570c590046322801100b61984326863f0dc5004621e80110c8a031498580bb00260234044838f13d6053413e80150106050c816824b08e20314009843d13d6121200ac74b018a10f4980856d261604cc816824b00f9004e062843d0c8a004c0108015004a076409281d4804b1d2c062843d04a6014c0399301096e15b200ac25100290086009802d018a10f40088645087e0a14029814d002b04d40ec40138166031421e86450026014c0ea81d90022147403440138e96031400886452602011cbaf843e8023004c00884430c8a43841f886610792110c1f8960d27fe04bc3a580c500ee15b409e814d04f601cc129815d03a9004e00886450026016c3678443028202fc06a811103ba03ea009c0110a661ac2008c025002a1914006820f026e004cb2d84430042004429781bb05c21e943204011826e04f40098443002224d4310879103aa13f4b0680bd019a00ca010c021032a069c317846b03ea441403f4025802a04f403840158c8a0054009800d054e19f200ac645002a110c10087990d2a14bc0ca821903c61e94bae401588861c7a009c44304fe05049fe8201143218143cc940900da187c03886948017000c0568a208013010c002c49f00ce12f2001c0050c8a0094001865d0015000e00a8025188a00246dc803b02da004c00186d100b60b043ca94692d0a5a34084846d01cd009600480151b7200ec0c9801300061b44002964327960b0411293410f2a098ca088a35015e132200aca350026000c0e6801300061b4400283350442005411e81f1038e02e40128035006202d201ac55f014100c6009800300621e54368800903b60014049938d137a14cc3e8920500f20b043fa930f075e00d431196eb02a6045c0c494d71e3d00960018013002a071c0f880e30bfe06d200ac221066a004c00186d10012076c0028025040a4f1c80c80b5002a14cc155938d00620d6c01b40319b761af46b94015800a004c00186d1004a081480c822704420a3c004968d01ae23fc0188d012ed20b9c00a403180621e3c3c04031816a101436b84c9130e2f9c07c8d9e804b0884147801300061b440048005067e0bd43ca83312b2e0ebc1608141261e0fcc00d947901ae00c49ac4003800a01342fa82630c3a197430f802500063114191804904420e0c027878d03220c64b7e90192e26101436b80850cda169a027c61f0cba18741c187910f1a08840c883312e263b143c0404d804a0014322800a806f17fc01b404988d2270401bc69b212900a6106822107060a6c0f381a4804b00249e59643032a5cc43c680d2802700140e281bf0012091c124832b00521e441e481ad0026009422684150776565c22d86450bfe3e4436b81dd0972002a014c005035a004c0e28009048e09241958025089a10542ff80a2804b00241238249065600140df802500261e540e281ad082600a400d85c30a02098c9e5805b060e010a014c32b0386071410681af070a155c14d808f021e0b24131809c804b0024002850729d223bc32e92c08027002412382490656001400981910662009428394e900a2083414d8468804b00140e281c300260024123824906560cc41e781ad08e606440df8795188a014400d83e90716)) (q (ReplayFast.packedGroup 6 0xf448792130922163c5fc81f6801700240018007009645a4380842722f6002c02d8a8917661492005c011000e000c0078005049a00a432e869304a2187c51040098006002400280071472012c1eb8593001613e400680a70e820d7c11984d4801710a400540158022001c001800f000a093432e87108023000c0088429087a106c00480070096001400a80268023002400280071472012c001800f002200548b481450002109c034917b07f20fdc018838507f608340c883dd0fa500560258701002e005428d92cd05bd005e38085a9259a0c2200ac04b0e0228e431483a9059a172c1618095098210d4053802e8023000c0048005000e28e402583d7001600340538741004d003627c8593009611c42c5875926a21354488890f121a0a54917400b8b2611748b480010b1601a49a883df121e484c00540078006003400380030496003c002801104420d44232848b07f200a4b49845b2dfa1a3451081cb003500460018011000a001c622921b0b120094213917b002e00641e885430a36158428c86690f4e0b7c488890d2e9a43bc189801505160b4c544805a8033000c01280170022109c8eb80070b120014622800f0032098c122834f093a16ac02c801d005a016c31492810dc50076213888f0e6e1924544808a8033009490d802100321e9c487890d150243bc2e8940d06b1006656089e7064d005e0088427111e000c125800f087a080c1da83f901620304062832b08b6016c07b85ab151200ec2a38733062100460028007188a000c90d824b085613e43ab800907ae164c22887a7121e243490990ef281a0d7c05382030b160f7c005c06309a9001e0018005000e003431283d7243613e4067825d0069001e3358003001e093402d82150012001c54483e5019e0974147858f06b2155409083108013003400140078006097401240038006001c02d80050032039a003c003002e185c002820d006e0bdc0ef825f040e23bc532865d0391000e00280030022005c0e480050d2228e400b8617000e2884068800b2f4650040ba80fa800f001434880170c2e00240038177035a4b72004c04b0012005c30b80051472000c39d846b02be06d4136842526ce4a440df82bf0daa1e5200bc005002e012c001841f003a0abc02d848f0e762a2200ec0050d22005e00b848e803317fc6dc86f6802f001401b801700b6077c28f8019003a131c00f80430cba0d0c2ff401f800a00dc17b86f10ce2455c45487a311aa1bac25e401d95521bda00cc005006e005c02d851f03be0854338841f084e1744455860f098e0d3455485a301be059c10e8d77003a010a00bc005010e001420f928b117212f42ff812b1b7205b413b85c88013002404885ff000a00dc0028017042a107c213917b03a6016c25e820d049a0bdc0ef851f052e097c2db82cf0de209148d780732416012407080b6802f002404880050096000c00c841f094a109c8bd8bb300b6004634882ae80130024008801702f605f43ca4017a802121c0c840038d26000a008c005006e002417b805b000a107c074844b2c4a17fa004c0090492091c1954009800a004401b8009027a05ec94f846a8023012c002841f006e005c213917b00224c7c2d984a5169e123a00bc01908be23d42b24011830606b40d4812d0099002612a86910159001600280113046002400683e507da019428d867107a2114416c8017086e150c94383bf00b61d5c3d8401788a25cbc253804b03060efcb72844e8023001400480110c8e003416f86f307ca150c1f687571856012c90d851b08a21e9c48788a703d24402008c009000a003c126805b042a003414783ed05be1bcc1f283130ea6062c00f867121b642c444d868b114a42640254005802e010c002848f0392173425e85b30ea21e7cb97804a800b005c0218011000a016a00bc01100120ef4329848f143a17fc00b849f01322264342401780120ef43298a1d094a16cc1d685ff091e4ff4a6284a700964bf423581830e9201bc35b8ec0802300241de801127fa10dc3c682f6802300241de96470c464b840ca80970032004434a80028023148c32b820d049a077c01593d7008e1ab2004c017001212941d884530022123c33885b3046612f2004c0170b66067c00b92eb00b600cc2ef820b04c6091400484a729361ca403c4009897a1d442478043001207246159421009500ce00b805b0066231c4668891114200e402190db091d00e60cf84a7013100ce1d4819f002e00441d8893f00860a1c32984a7146a02046d981fb1b72112c01f401780220bcc1d88039009600cc254819f0852608c8b48001028a4fcc02d806907be417419c8655007a2444487922d242601041d493312f26005c14a84c1127e0c9a020c309127e010201ec679013e00f2019c039009619e40088701006616a4b2291d3122a00f64a485c08067012c38086790066217c487896a8067012c3808679001e0bcc1d8803d121a43bca06804f0416098c1228435069e12542fc84710c5a00cc34a8994809f229c909887b0752012c380830d2666013c29291c50afe1bc41ef87950c2e0f5437486130a49013e1d4933d0a4900f642283a900961c0433c82f30762027c4a4874f043e013c146803d0615013e025809f0e9e087c33c87011292211443d83a907c60f84027830b0f12099c218933321d60f0427885dd023a) (q (ReplayFast.packedGroup 2 0x1c51c80110002016c126865d0d26002400a80d104a2094c0d782708013004400380030002016c32e800f049a00143498cbd0016012c1b9802300aa079c93f805d01962b34034840d0089000600480070006002c002804b0026109c8bd8bb315121494214800100d20f7c544804b084e45ec56e87830caa) (ReplayFast.packedGroup 0 0x28003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34313 : (runProg 6 (evenMask 217) (s34313,get4 s34313 0) p34313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h91 h112 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have good : Claims4 f s34313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7608,(R u1 Z4 1)⟩,⟨Z724,(R (R Z4614 u62 62) u107 107),Z724,Z724⟩,⟨(R Z1469 u61 61),(R Z5609 u32 32),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7089,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z167 68),Z3647,Z7756,(R u68 Z167 68)⟩,⟨Z911,(R Z5017 u56 56),Z911,Z911⟩,⟨Z1646,(R (R Z5853 u56 56) u115 115),Z1646,Z1646⟩,⟨Z2416,Z7200,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z353 4),Z3861,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1092,(R Z5235 u32 32),Z1092,Z1092⟩,⟨(R u68 Z1857 68),Z6829,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,Z7340,Z2704,Z2704⟩⟩,⟨⟨Z595,(R Z4330 u91 91),Z595,Z595⟩,⟨Z1211,(R (R Z5462 u62 62) u91 91),Z1211,Z1211⟩,⟨Z2003,Z6961,Z2003,Z2003⟩,⟨(R u57 Z2927 57),Z7479,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,Z7649,(R u65 Z25 65)⟩,⟨Z742,(R (R Z4714 u56 56) u62 62),Z742,Z742⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R Z5641 u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R (R Z2290 u107 107) u112 112),Z7122,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3713,Z7788,(R u65 Z207 65)⟩,⟨(R Z966 u115 115),(R Z5084 u56 56),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1724,Z6533,Z1724,Z1724⟩,⟨(R u48 Z2459 48),Z7229,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4108 u56 56),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1119,(R (R Z5308 u56 56) u62 62),Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z6871,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7392,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z641,(R Z4422 u32 32),Z641,Z641⟩,⟨Z1231,(R Z5509 u32 32),Z1231,Z1231⟩,⟨Z2025,Z7003,Z2025,Z2025⟩,⟨(R (R Z3209 u122 122) u125 125),Z7508,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3551,Z7691,(R u68 (R u65 Z64 65) 68)⟩,⟨Z758,(R Z4937 u91 91),Z758,Z758⟩,⟨(R u78 Z1542 78),Z5709,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7141,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z268 78),Z3758,Z7830,(R u78 Z268 78)⟩,⟨(R u68 Z1002 68),(R Z5121 u32 32),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1762,Z6731,Z1762,Z1762⟩,⟨(R u48 Z2476 48),Z7261,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4169 u115 115),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1151,Z5353,Z1151,Z1151⟩,⟨Z1944,Z6909,Z1944,Z1944⟩,⟨(R u117 Z2784 117),Z7424,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4449 u32 32) u115 115),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1313,Z5543,Z1313,Z1313⟩,⟨(R Z2077 u112 112),Z7034,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3355,Z7540,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,Z7721,(R u4 Z150 4)⟩,⟨(R u65 Z849 65),(R Z4980 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,(R Z5775 u56 56),Z1581,Z1581⟩,⟨(R u78 Z2394 78),Z7179,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z327,Z3799,Z327,Z327⟩,⟨(R u117 Z1056 117),(R (R Z5188 u56 56) u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6765,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7294,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z555 4),Z4260,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1175,(R Z5419 u91 91),Z1175,Z1175⟩,⟨Z1966,Z6933,Z1966,Z1966⟩,⟨(R u117 Z2848 117),Z7453,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z708,(R Z4508 u62 62),Z708,Z708⟩,⟨Z1396,(R (R Z5582 u56 56) u62 62),Z1396,Z1396⟩,⟨Z2149,Z7058,Z2149,Z2149⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,Z7620,(R u1 Z11 1)⟩,⟨Z729,(R Z4642 u62 62),Z729,Z729⟩,⟨(R Z1473 u61 61),(R (R Z5615 u32 32) u62 62),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2196,Z7096,Z2196,Z2196⟩⟩,⟨⟨(R u68 Z171 68),Z3672,Z7761,(R u68 Z171 68)⟩,⟨Z916,(R Z5032 u56 56),Z916,Z916⟩,⟨(R Z1656 u128 128),Z5989,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u63 Z2421 63),Z7205,(R u63 Z2421 63),(R u63 Z2421 63)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1103,(R (R Z5245 u32 32) u62 62),Z1103,Z1103⟩,⟨(R u68 Z1863 68),Z6836,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2709 124),Z7356,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4362 u62 62) u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1216,(R (R Z5475 u91 91) u107 107),Z1216,Z1216⟩,⟨Z2008,Z6968,Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z7489,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7664,(R u65 Z29 65)⟩,⟨Z746,Z4907,Z746,Z746⟩,⟨(R u78 Z1529 78),(R Z5661 u62 62),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2316 u61 61),Z7126,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7799,(R u65 Z214 65)⟩,⟨Z970,(R Z5092 u91 91),Z970,Z970⟩,⟨Z1736,Z6549,Z1736,Z1736⟩,⟨(R u48 Z2463 48),Z7242,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4116 u62 62),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1123,(R (R Z5323 u56 56) u91 91),Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z6886,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z7400,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4429 u32 32),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u57 Z1239 57),(R Z5515 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2029,Z7012,Z2029,Z2029⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3569,Z7695,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z786 78),(R Z4950 u62 62),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1548,(R (R Z5723 u62 62) u107 107),Z1548,Z1548⟩,⟨(R u48 Z2350 48),Z7149,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z281,Z3778,Z7840,Z281⟩,⟨(R u68 Z1010 68),(R Z5136 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1770,Z6744,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7269,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z512,(R Z4181 u62 62),Z512,Z512⟩,⟨Z1157,(R Z5371 u62 62),Z1157,Z1157⟩,⟨Z1949,Z6913,Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z7434,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4456 u32 32) u56 56),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5549 u62 62),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z2081 u112 112),Z7041,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3373,Z7555,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3601,Z7733,(R u4 Z155 4)⟩,⟨Z885,(R (R Z4987 u32 32) u56 56),Z885,Z885⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5784 u56 56) u62 62),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u48 Z2403 48),Z7186,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z332,Z3805,Z332,Z332⟩,⟨(R u117 Z1064 117),(R Z5208 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z6784,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z7298,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z563 4),Z4274,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1179,(R (R Z5429 u62 62) u91 91),Z1179,Z1179⟩,⟨Z1973,Z6937,Z1973,Z1973⟩,⟨Z2895,Z7457,Z2895,Z2895⟩⟩,⟨⟨Z712,(R Z4536 u115 115),Z712,Z712⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5592 u32 32),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2157,Z7071,Z2157,Z2157⟩,⟨Z3424,Z7588,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7628,(R u1 Z15 1)⟩,⟨Z734,(R Z4678 u56 56),Z734,Z734⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5621 u32 32) u56 56) u107 107),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2212 u59 59),Z7107,(R Z2212 u59 59),(R Z2212 u59 59)⟩⟩,⟨⟨Z175,Z3680,Z7772,Z175⟩,⟨Z928,(R (R Z5049 u62 62) u115 115),Z928,Z928⟩,⟨(R u1 Z1663 1),Z6197,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7217,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1108,(R Z5273 u56 56),Z1108,Z1108⟩,⟨(R u53 Z1874 53),Z6845,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z7367,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4382,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1221,(R (R Z5484 u56 56) u91 91),Z1221,Z1221⟩,⟨Z2012,Z6982,Z2012,Z2012⟩,⟨(R u124 (R u123 Z3088 123) 124),Z7494,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,Z7679,(R u65 Z33 65)⟩,⟨Z750,(R Z4922 u91 91),Z750,Z750⟩,⟨Z1533,(R (R Z5676 u56 56) u107 107),Z1533,Z1533⟩,⟨(R Z2321 u61 61),Z7131,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z228,Z3730,Z7809,Z228⟩,⟨(R u4 Z980 4),(R Z5110 u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z6581,Z1744,Z1744⟩,⟨(R u48 Z2467 48),Z7249,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z462 u14 14),Z4142,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1127,(R Z5340 u32 32),Z1127,Z1127⟩,⟨Z1919,Z6898,Z1919,Z1919⟩,⟨Z2753,Z7406,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4434 u32 32) u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1288,(R Z5527 u115 115),Z1288,Z1288⟩,⟨(R u48 Z2045 48),Z7019,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3325,Z7523,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3581,Z7703,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z796 78),(R Z4956 u91 91),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u63 Z1566 63),(R (R Z5748 u56 56) u62 62),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2380,Z7167,Z2380,Z2380⟩⟩,⟨⟨Z302,Z3786,Z7849,Z302⟩,⟨(R u68 Z1016 68),(R Z5155 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,Z6753,Z1788,Z1788⟩,⟨Z2582,Z7279,Z2582,Z2582⟩⟩,⟨⟨(R Z541 u107 107),Z4199,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1162,(R (R Z5388 u62 62) u107 107),Z1162,Z1162⟩,⟨Z1954,Z6918,Z1954,Z1954⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7441,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4464 u32 32) u62 62),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1346,(R Z5561 u115 115),Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z7045,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7567,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,Z7738,(R u68 Z159 68)⟩,⟨Z891,(R Z4998 u56 56),Z891,Z891⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5805 u62 62) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7192,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1070,(R (R Z5218 u56 56) u91 91),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z6790,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z7304,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z580 68),(R Z4300 u56 56),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1183,(R (R (R Z5434 u32 32) u91 91) u107 107),Z1183,Z1183⟩,⟨Z1977,Z6942,Z1977,Z1977⟩,⟨Z2904,Z7464,Z2904,Z2904⟩⟩,⟨⟨Z716,Z4566,Z716,Z716⟩,⟨(R u124 Z1433 124),(R Z5598 u32 32),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2161,Z7077,Z2161,Z2161⟩,⟨Z3430,Z7592,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7643,(R u65 Z21 65)⟩,⟨Z738,(R (R Z4701 u62 62) u115 115),Z738,Z738⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5628 u32 32) u56 56),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u48 Z2243 48),Z7118,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3686,Z7783,(R u1 Z186 1)⟩,⟨Z940,(R Z5060 u32 32),Z940,Z940⟩,⟨(R u65 Z1698 65),Z6361,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2455 48),Z7223,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4071 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1115,(R Z5298 u115 115),Z1115,Z1115⟩,⟨(R u53 Z1885 53),Z6854,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z7384,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4414 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1226,(R (R Z5497 u62 62) u91 91),Z1226,Z1226⟩,⟨Z2021,Z6992,Z2021,Z2021⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7498,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,Z7685,(R u4 (R u1 Z38 1) 4)⟩,⟨Z754,Z4927,Z754,Z754⟩,⟨(R u78 Z1538 78),(R Z5696 u62 62),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2336,Z7135,Z2336,Z2336⟩⟩,⟨⟨Z251,Z3738,Z7820,Z251⟩,⟨(R u4 Z987 4),(R Z5116 u32 32),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1752,Z6722,Z1752,Z1752⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7253,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4154 u107 107),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1135,(R Z5346 u32 32),Z1135,Z1135⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,⟨(R u117 Z2780 117),Z7413,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4440 u32 32),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1302,Z5536,Z1302,Z1302⟩,⟨Z2062,Z7027,Z2062,Z2062⟩,⟨Z3341,Z7528,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3586,Z7715,(R u4 Z145 4)⟩,⟨(R u1 Z814 1),Z4969,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1570,Z5762,Z1570,Z1570⟩,⟨(R u78 Z2384 78),Z7175,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z316,Z3793,Z316,Z316⟩,⟨(R u53 Z1032 53),(R Z5170 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1813 u107 107),Z6758,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2599,Z7284,Z2599,Z2599⟩⟩,⟨⟨Z546,(R Z4245 u62 62),Z546,Z546⟩,⟨Z1167,(R Z5406 u62 62),Z1167,Z1167⟩,⟨Z1962,Z6923,Z1962,Z1962⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7448,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4498 u56 56),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1363 u59 59),(R Z5573 u56 56),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2136,Z7049,Z2136,Z2136⟩,⟨Z3390,Z7575,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,Z7748,(R u68 Z163 68)⟩,⟨Z899,(R Z5008 u56 56),Z899,Z899⟩,⟨Z1638,(R Z5826 u62 62),Z1638,Z1638⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7196,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩⟩,⟨⟨(R u4 Z346 4),Z3839,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1087,Z5225,Z1087,Z1087⟩,⟨(R u68 Z1848 68),Z6809,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u60 60),Z7310,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4315 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5441 u32 32) u62 62) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1990,Z6949,Z1990,Z1990⟩,⟨(R Z2909 u128 128),Z7471,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z720,(R Z4582 u62 62),Z720,Z720⟩,⟨(R u124 Z1439 124),(R (R Z5603 u32 32) u115 115),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2177,Z7084,Z2177,Z2177⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7609,(R u1 Z8 1)⟩,⟨Z725,(R (R Z4616 u62 62) u107 107),Z725,Z725⟩,⟨(R Z1470 u61 61),(R Z5611 u32 32),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7091,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z168 68),Z3649,Z7757,(R u68 Z168 68)⟩,⟨Z913,(R Z5019 u62 62),Z913,Z913⟩,⟨Z1649,(R (R Z5855 u62 62) u115 115),Z1649,Z1649⟩,⟨(R u63 Z2417 63),Z7202,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1093,(R Z5237 u32 32),Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z6831,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2705,Z7343,Z2705,Z2705⟩⟩,⟨⟨Z599,(R Z4338 u91 91),Z599,Z599⟩,⟨Z1212,(R Z5467 u91 91),Z1212,Z1212⟩,⟨Z2004,Z6964,Z2004,Z2004⟩,⟨(R u57 Z2928 57),Z7480,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,Z7656,(R u65 Z26 65)⟩,⟨Z743,(R (R Z4715 u56 56) u62 62),Z743,Z743⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z5643 u32 32) u56 56) u115 115),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2295,Z7123,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z208 65),Z3715,Z7791,(R u65 Z208 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z5086 u62 62),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1729,Z6537,Z1729,Z1729⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7235,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4113 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1120,(R Z5315 u91 91),Z1120,Z1120⟩,⟨(R u117 Z1905 117),Z6875,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7395,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z644,(R Z4424 u32 32),Z644,Z644⟩,⟨Z1232,(R Z5511 u32 32),Z1232,Z1232⟩,⟨Z2026,Z7005,Z2026,Z2026⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7509,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7692,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z767 48),Z4938,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u78 Z1543 78),(R Z5715 u62 62),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7142,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z269 78),Z3762,Z7833,(R u78 Z269 78)⟩,⟨(R u68 Z1004 68),(R (R Z5122 u32 32) u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1763,Z6734,Z1763,Z1763⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z490,(R Z4174 u56 56),Z490,Z490⟩,⟨Z1154,(R Z5354 u107 107),Z1154,Z1154⟩,⟨Z1945,Z6910,Z1945,Z1945⟩,⟨(R u117 Z2785 117),Z7425,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4453 u32 32) u56 56),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1328,Z5545,Z1328,Z1328⟩,⟨(R Z2078 u112 112),Z7038,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3357,Z7542,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z7727,(R u4 Z152 4)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4981 u32 32),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1582,(R Z5777 u62 62),Z1582,Z1582⟩,⟨(R Z2395 u112 112),Z7182,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨(R u117 Z1058 117),(R Z5193 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z6768,Z1818,Z1818⟩,⟨(R Z2609 u113 113),Z7295,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4261 u32 32),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1176,(R Z5421 u91 91),Z1176,Z1176⟩,⟨Z1970,Z6934,Z1970,Z1970⟩,⟨(R (R Z2857 u115 115) u127 127),Z7454,(R (R Z2857 u115 115) u127 127),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨Z709,Z4516,Z709,Z709⟩,⟨Z1397,(R Z5588 u32 32),Z1397,Z1397⟩,⟨Z2151,Z7065,Z2151,Z2151⟩,⟨Z3418,Z7584,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7624,(R u1 Z12 1)⟩,⟨Z730,(R Z4643 u62 62),Z730,Z730⟩,⟨Z1475,(R (R Z5617 u32 32) u107 107),Z1475,Z1475⟩,⟨Z2198,Z7097,Z2198,Z2198⟩⟩,⟨⟨(R u68 Z172 68),Z3674,Z7763,(R u68 Z172 68)⟩,⟨Z917,(R Z5034 u62 62),Z917,Z917⟩,⟨(R Z1657 u128 128),Z6061,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2442,Z7206,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1104,(R Z5256 u62 62),Z1104,Z1104⟩,⟨(R u68 Z1864 68),Z6839,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2710 124),Z7359,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4364 u62 62) u91 91),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1217,(R (R (R Z5477 u56 56) u91 91) u107 107),Z1217,Z1217⟩,⟨Z2009,Z6972,Z2009,Z2009⟩,⟨(R u57 Z2956 57),Z7491,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7670,(R u65 Z30 65)⟩,⟨Z747,(R Z4917 u56 56),Z747,Z747⟩,⟨Z1530,Z5664,Z1530,Z1530⟩,⟨(R Z2318 u61 61),Z7128,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u65 Z218 65),Z3722,Z7800,(R u65 Z218 65)⟩,⟨(R u4 Z973 4),(R (R Z5098 u56 56) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1737,Z6553,Z1737,Z1737⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7244,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z440,(R Z4130 u91 91),Z440,Z440⟩,⟨Z1124,(R (R Z5325 u62 62) u91 91),Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z6890,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z7401,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4430 u32 32),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u57 Z1242 57),(R (R Z5516 u32 32) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z7013,Z2030,Z2030⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,Z7699,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z787 78),(R Z4952 u91 91),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1553,(R Z5730 u62 62),Z1553,Z1553⟩,⟨Z2353,Z7153,Z2353,Z2353⟩⟩,⟨⟨Z289,Z3780,Z7843,Z289⟩,⟨(R u68 Z1012 68),(R Z5146 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1773,Z6745,Z1773,Z1773⟩,⟨Z2560,Z7274,Z2560,Z2560⟩⟩,⟨⟨Z514,(R Z4182 u62 62),Z514,Z514⟩,⟨Z1158,(R Z5378 u56 56),Z1158,Z1158⟩,⟨Z1950,Z6914,Z1950,Z1950⟩,⟨(R u117 Z2789 117),Z7435,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4461 u32 32) u62 62),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5551 u107 107),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R Z2082 u112 112),Z7042,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3375,Z7558,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3602,Z7734,(R u4 Z156 4)⟩,⟨Z887,(R (R Z4989 u32 32) u62 62),Z887,Z887⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5790 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7189,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩⟩,⟨⟨Z333,Z3806,Z333,Z333⟩,⟨(R u117 Z1065 117),(R (R Z5209 u32 32) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z6785,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2634 u59 59),Z7301,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4293 u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1180,(R (R Z5431 u32 32) u91 91),Z1180,Z1180⟩,⟨Z1974,Z6938,Z1974,Z1974⟩,⟨Z2897,Z7458,Z2897,Z2897⟩⟩,⟨⟨Z713,(R Z4545 u62 62),Z713,Z713⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5593 u32 32) u115 115),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2158,Z7072,Z2158,Z2158⟩,⟨Z3425,Z7589,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,Z7633,(R u1 Z17 1)⟩,⟨Z735,(R Z4679 u56 56),Z735,Z735⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z5623 u32 32) u62 62) u107 107),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2214 u59 59),Z7108,(R Z2214 u59 59),(R Z2214 u59 59)⟩⟩,⟨⟨(R u1 Z176 1),Z3682,Z7773,(R u1 Z176 1)⟩,⟨Z932,(R (R Z5052 u56 56) u62 62),Z932,Z932⟩,⟨(R u1 Z1677 1),Z6253,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7218,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1110,(R Z5275 u62 62),Z1110,Z1110⟩,⟨(R u53 Z1877 53),Z6850,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),Z7374,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4406 u56 56),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1222,(R (R Z5486 u62 62) u91 91),Z1222,Z1222⟩,⟨Z2013,Z6986,Z2013,Z2013⟩,⟨(R u124 Z3098 124),Z7495,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,Z7680,(R u65 Z34 65)⟩,⟨Z751,Z4923,Z751,Z751⟩,⟨(R u78 Z1534 78),(R (R Z5678 u62 62) u107 107),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2323,Z7132,Z2323,Z2323⟩⟩,⟨⟨Z238,Z3733,Z7812,Z238⟩,⟨(R u4 Z982 4),(R Z5111 u56 56),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1746,Z6714,Z1746,Z1746⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7250,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4143,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1128,(R Z5342 u32 32),Z1128,Z1128⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z7408,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4437 u32 32),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1299,(R Z5528 u56 56),Z1299,Z1299⟩,⟨Z2057,Z7020,Z2057,Z2057⟩,⟨Z3331,Z7525,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3582,Z7706,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z798 78),(R (R Z4962 u56 56) u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1567,(R Z5753 u107 107),Z1567,Z1567⟩,⟨(R u78 Z2381 78),Z7170,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z303,Z3787,Z303,Z303⟩,⟨Z1018,(R Z5157 u107 107),Z1018,Z1018⟩,⟨Z1789,Z6754,Z1789,Z1789⟩,⟨Z2583,Z7280,Z2583,Z2583⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4202 u32 32),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1163,(R Z5393 u56 56),Z1163,Z1163⟩,⟨Z1955,Z6919,Z1955,Z1955⟩,⟨(R u53 Z2818 53),Z7444,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z701 78),Z4472,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1347,(R Z5562 u56 56),Z1347,Z1347⟩,⟨(R u57 Z2097 57),Z7046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,Z7568,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,Z7739,(R u68 Z160 68)⟩,⟨Z894,(R Z5000 u62 62),Z894,Z894⟩,⟨Z1634,(R (R (R Z5809 u62 62) u107 107) u115 115),Z1634,Z1634⟩,⟨(R u48 Z2408 48),Z7193,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1076,(R (R Z5220 u62 62) u91 91),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z6793,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z7305,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z581 68),(R Z4305 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1203 u32 32),(R (R Z5435 u32 32) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1982,Z6943,Z1982,Z1982⟩,⟨(R Z2906 u128 128),Z7465,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z717,(R Z4569 u115 115),Z717,Z717⟩,⟨(R u124 Z1435 124),(R (R Z5599 u32 32) u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2162,Z7079,Z2162,Z2162⟩,⟨Z3441,Z7593,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7644,(R u65 Z22 65)⟩,⟨Z739,(R (R Z4702 u62 62) u115 115),Z739,Z739⟩,⟨Z1500,(R (R Z5630 u32 32) u62 62),Z1500,Z1500⟩,⟨(R Z2266 u60 60),Z7119,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z193 1),Z3707,Z7784,(R u1 Z193 1)⟩,⟨Z941,(R Z5071 u62 62),Z941,Z941⟩,⟨(R (R Z1706 u105 105) u113 113),Z6409,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u48 Z2456 48),Z7224,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4072 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1116,(R Z5301 u62 62),Z1116,Z1116⟩,⟨(R u53 Z1888 53),Z6859,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z7385,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4415 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1228,(R (R (R Z5499 u56 56) u91 91) u115 115),Z1228,Z1228⟩,⟨Z2022,Z6995,Z2022,Z2022⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7499,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3547,Z7688,(R u4 (R u1 Z39 1) 4)⟩,⟨Z755,Z4929,Z755,Z755⟩,⟨Z1539,(R (R Z5698 u56 56) u115 115),Z1539,Z1539⟩,⟨(R (R Z2342 u105 105) u125 125),Z7137,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R Z254 u14 14),Z3739,Z7823,(R Z254 u14 14)⟩,⟨(R u4 Z989 4),(R Z5117 u32 32),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1755,Z6725,Z1755,Z1755⟩,⟨(R u48 Z2472 48),Z7254,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,⟨Z1136,(R (R Z5347 u32 32) u115 115),Z1136,Z1136⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z7414,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4445 u32 32),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1304,(R Z5537 u115 115),Z1304,Z1304⟩,⟨Z2066,Z7028,Z2066,Z2066⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3589,Z7718,(R u4 Z146 4)⟩,⟨Z833,(R Z4974 u115 115),Z833,Z833⟩,⟨(R u63 Z1571 63),(R Z5763 u115 115),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2391,Z7176,Z2391,Z2391⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨(R u53 Z1038 53),(R Z5179 u56 56),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1814 u115 115),Z6760,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2602,Z7287,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z548 4),(R Z4246 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1169,(R (R Z5410 u62 62) u115 115),Z1169,Z1169⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z7449,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z705,(R Z4499 u56 56),Z705,Z705⟩,⟨(R Z1364 u59 59),(R Z5575 u62 62),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2143,Z7050,Z2143,Z2143⟩,⟨Z3412,Z7576,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,Z7749,(R u68 Z164 68)⟩,⟨Z901,(R Z5010 u62 62),Z901,Z901⟩,⟨Z1640,(R (R Z5828 u56 56) u115 115),Z1640,Z1640⟩,⟨Z2412,Z7197,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z347 4),Z3840,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨(R u68 Z1851 68),Z6815,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7317,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4318 u32 32) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5448 u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1995,Z6955,Z1995,Z1995⟩,⟨(R Z2910 u128 128),Z7474,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z721,(R Z4583 u62 62),Z721,Z721⟩,⟨(R Z1441 u91 91),(R (R Z5604 u32 32) u56 56),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2180,Z7085,Z2180,Z2180⟩,⟨Z3447,Z7601,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,Z7615,(R u1 Z9 1)⟩,⟨Z726,(R Z4629 u115 115),Z726,Z726⟩,⟨(R Z1471 u61 61),(R (R Z5612 u32 32) u115 115),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7092,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z169 68),Z3651,Z7759,(R u68 Z169 68)⟩,⟨Z914,(R Z5021 u107 107),Z914,Z914⟩,⟨(R Z1654 u128 128),(R (R Z5858 u56 56) u62 62),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 Z2418 63),Z7203,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1098,(R Z5241 u32 32),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z6833,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2706 124),Z7350,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z615,(R Z4346 u91 91),Z615,Z615⟩,⟨Z1213,(R (R Z5469 u56 56) u91 91),Z1213,Z1213⟩,⟨Z2005,Z6965,Z2005,Z2005⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z7483,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z7657,(R u65 Z27 65)⟩,⟨Z744,(R (R Z4716 u56 56) u62 62),Z744,Z744⟩,⟨Z1527,(R (R (R Z5645 u32 32) u62 62) u115 115),Z1527,Z1527⟩,⟨Z2299,Z7124,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z212 65),Z3716,Z7794,(R u65 Z212 65)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5088 u91 91),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1734,Z6541,Z1734,Z1734⟩,⟨(R u48 Z2461 48),Z7238,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4114 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,(R Z5317 u91 91),Z1121,Z1121⟩,⟨(R u117 Z1907 117),Z6878,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z7398,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z651,(R Z4425 u32 32),Z651,Z651⟩,⟨Z1233,(R (R Z5512 u32 32) u107 107),Z1233,Z1233⟩,⟨Z2027,Z7006,Z2027,Z2027⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7512,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,Z7693,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4939 u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1545 78),(R Z5717 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2348,Z7143,Z2348,Z2348⟩⟩,⟨⟨(R u78 Z274 78),Z3763,Z7834,(R u78 Z274 78)⟩,⟨(R u68 Z1006 68),(R (R Z5123 u32 32) u56 56),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1764,Z6738,Z1764,Z1764⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z493,(R Z4175 u56 56),Z493,Z493⟩,⟨Z1155,(R Z5359 u56 56),Z1155,Z1155⟩,⟨Z1946,Z6911,Z1946,Z1946⟩,⟨(R u117 Z2786 117),Z7430,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4454 u32 32) u56 56),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1335 u89 89),(R Z5546 u115 115),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2079,Z7039,Z2079,Z2079⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z7728,(R u4 Z153 4)⟩,⟨Z864,(R (R Z4982 u32 32) u107 107),Z864,Z864⟩,⟨Z1587,(R (R Z5779 u56 56) u115 115),Z1587,Z1587⟩,⟨Z2401,Z7184,Z2401,Z2401⟩⟩,⟨⟨Z329,Z3801,Z329,Z329⟩,⟨(R u117 Z1059 117),Z5194,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z6776,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7296,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4262 u32 32),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1177,(R Z5425 u91 91),Z1177,Z1177⟩,⟨Z1971,Z6935,Z1971,Z1971⟩,⟨Z2891,Z7455,Z2891,Z2891⟩⟩,⟨⟨Z710,(R Z4520 u107 107),Z710,Z710⟩,⟨(R Z1415 u32 32),(R (R Z5589 u32 32) u107 107),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2154,Z7068,Z2154,Z2154⟩,⟨Z3420,Z7585,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3477,Z7625,(R u1 Z13 1)⟩,⟨Z732,(R Z4644 u62 62),Z732,Z732⟩,⟨Z1476,(R (R Z5619 u32 32) u107 107),Z1476,Z1476⟩,⟨Z2207,Z7098,Z2207,Z2207⟩⟩,⟨⟨(R u68 Z173 68),Z3675,Z7766,(R u68 Z173 68)⟩,⟨Z921,(R Z5043 u56 56),Z921,Z921⟩,⟨(R Z1658 u128 128),Z6129,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7212,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1105,(R Z5263 u115 115),Z1105,Z1105⟩,⟨Z1865,Z6840,Z1865,Z1865⟩,⟨(R Z2715 u115 115),Z7364,(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4370 u32 32),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1218,(R (R (R Z5479 u62 62) u91 91) u107 107),Z1218,Z1218⟩,⟨Z2010,Z6978,Z2010,Z2010⟩,⟨(R u124 (R u123 Z3086 123) 124),Z7492,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7674,(R u65 Z31 65)⟩,⟨Z748,(R Z4919 u62 62),Z748,Z748⟩,⟨Z1531,(R Z5668 u56 56),Z1531,Z1531⟩,⟨(R Z2319 u61 61),Z7129,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u65 Z219 65),Z3725,Z7805,(R u65 Z219 65)⟩,⟨(R u4 Z976 4),(R (R Z5100 u62 62) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1738,Z6557,Z1738,Z1738⟩,⟨(R u48 Z2465 48),Z7245,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z456,Z4135,Z456,Z456⟩,⟨Z1125,(R Z5336 u56 56),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z6891,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7402,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4432 u32 32),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u57 Z1248 57),(R (R Z5517 u32 32) u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2032 48),Z7014,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3321,Z7519,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3574,Z7701,(R u68 (R u65 Z115 65) 68)⟩,⟨Z790,(R (R Z4953 u32 32) u91 91),Z790,Z790⟩,⟨Z1564,(R Z5741 u62 62),Z1564,Z1564⟩,⟨(R u48 Z2359 48),Z7160,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z291,Z3782,Z7844,Z291⟩,⟨(R u68 Z1013 68),(R Z5148 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z6748,Z1782,Z1782⟩,⟨Z2576,Z7275,Z2576,Z2576⟩⟩,⟨⟨Z515,(R Z4184 u62 62),Z515,Z515⟩,⟨Z1160,(R Z5380 u62 62),Z1160,Z1160⟩,⟨Z1951,Z6915,Z1951,Z1951⟩,⟨Z2805,Z7438,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4462 u32 32) u62 62),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5554 u107 107) u115 115),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u57 Z2086 57),Z7043,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7561,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3603,Z7735,(R u4 Z157 4)⟩,⟨Z888,Z4992,Z888,Z888⟩,⟨(R Z1603 u127 127),(R (R Z5792 u56 56) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u48 Z2405 48),Z7190,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z334,Z3808,Z334,Z334⟩,⟨(R u117 Z1067 117),(R Z5210 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z6787,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2635 u59 59),Z7302,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4295 u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1181,(R (R Z5432 u32 32) u91 91),Z1181,Z1181⟩,⟨Z1975,Z6940,Z1975,Z1975⟩,⟨Z2898,Z7459,Z2898,Z2898⟩⟩,⟨⟨Z714,(R Z4546 u62 62),Z714,Z714⟩,⟨Z1431,(R (R Z5594 u32 32) u56 56),Z1431,Z1431⟩,⟨Z2159,Z7073,Z2159,Z2159⟩,⟨Z3427,Z7590,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7640,(R u1 Z18 1)⟩,⟨Z736,(R Z4685 u62 62),Z736,Z736⟩,⟨(R Z1497 u125 125),(R Z5626 u32 32),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2215 u59 59),Z7113,(R Z2215 u59 59),(R Z2215 u59 59)⟩⟩,⟨⟨(R u1 Z180 1),Z3683,Z7779,(R u1 Z180 1)⟩,⟨Z935,(R Z5058 u91 91),Z935,Z935⟩,⟨(R u65 Z1689 65),Z6309,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7220,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1113,(R (R Z5283 u62 62) u107 107),Z1113,Z1113⟩,⟨(R u53 Z1879 53),Z6852,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z7380,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4408 u56 56),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1223,(R (R Z5494 u91 91) u115 115),Z1223,Z1223⟩,⟨Z2016,Z6988,Z2016,Z2016⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7496,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,Z7682,(R u4 (R u1 Z36 1) 4)⟩,⟨Z752,(R Z4924 u32 32),Z752,Z752⟩,⟨(R u78 Z1536 78),(R Z5683 u56 56),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2325,Z7133,Z2325,Z2325⟩⟩,⟨⟨(R Z249 u14 14),Z3735,Z7813,(R Z249 u14 14)⟩,⟨(R u4 Z984 4),(R Z5113 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1749,Z6716,Z1749,Z1749⟩,⟨(R u48 Z2469 48),Z7251,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z467 78),Z4146,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1129,(R (R Z5343 u32 32) u107 107),Z1129,Z1129⟩,⟨Z1931,Z6902,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z7411,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4438 u32 32),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1300,(R Z5530 u62 62),Z1300,Z1300⟩,⟨Z2059,Z7023,Z2059,Z2059⟩,⟨Z3335,Z7526,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3583,Z7708,(R u4 Z143 4)⟩,⟨(R Z809 u112 112),(R (R Z4964 u62 62) u91 91),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u63 Z1568 63),(R (R Z5757 u56 56) u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2382,Z7173,Z2382,Z2382⟩⟩,⟨⟨Z306,Z3789,Z306,Z306⟩,⟨Z1023,(R (R Z5163 u62 62) u107 107),Z1023,Z1023⟩,⟨Z1790,Z6755,Z1790,Z1790⟩,⟨Z2585,Z7281,Z2585,Z2585⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4204 u32 32),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1164,(R Z5395 u62 62),Z1164,Z1164⟩,⟨Z1959,Z6921,Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z7445,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z702 78),Z4491,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1349,(R Z5564 u62 62),Z1349,Z1349⟩,⟨(R u57 Z2099 57),Z7047,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3386,Z7573,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,Z7742,(R u68 Z161 68)⟩,⟨Z895,(R Z5003 u107 107),Z895,Z895⟩,⟨Z1635,(R (R (R Z5812 u56 56) u62 62) u107 107),Z1635,Z1635⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7194,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1079,(R Z5222 u32 32),Z1079,Z1079⟩,⟨(R u4 Z1837 4),Z6803,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z7307,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z583 68),(R Z4306 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R (R Z5438 u32 32) u91 91) u115 115),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z1984,Z6944,Z1984,Z1984⟩,⟨(R Z2907 u128 128),Z7469,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z718,(R Z4574 u56 56),Z718,Z718⟩,⟨(R u124 Z1436 124),(R Z5600 u32 32),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2173,Z7082,Z2173,Z2173⟩,⟨Z3443,Z7594,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7647,(R u65 Z23 65)⟩,⟨Z740,(R (R Z4704 u62 62) u115 115),Z740,Z740⟩,⟨Z1505,(R (R Z5638 u32 32) u115 115),Z1505,Z1505⟩,⟨(R u124 Z2282 124),Z7120,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3710,Z7785,(R u65 Z202 65)⟩,⟨Z942,(R Z5075 u32 32),Z942,Z942⟩,⟨Z1712,Z6453,Z1712,Z1712⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7227,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4080,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1117,(R (R Z5303 u56 56) u115 115),Z1117,Z1117⟩,⟨(R u53 Z1891 53),Z6860,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),Z7388,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4416 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1229,(R (R (R Z5501 u62 62) u91 91) u115 115),Z1229,Z1229⟩,⟨Z2023,Z6997,Z2023,Z2023⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7501,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3548,Z7689,(R u68 (R u65 Z62 65) 68)⟩,⟨Z756,Z4931,Z756,Z756⟩,⟨(R u78 Z1540 78),(R (R Z5700 u62 62) u115 115),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7139,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z262 78),Z3741,Z7824,(R u78 Z262 78)⟩,⟨(R u4 Z990 4),(R (R Z5118 u32 32) u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1760,Z6727,Z1760,Z1760⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7255,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4166,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1137,(R (R Z5348 u32 32) u56 56),Z1137,Z1137⟩,⟨Z1939,Z6907,Z1939,Z1939⟩,⟨(R u117 Z2782 117),Z7419,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4446 u32 32),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1305,(R Z5540 u62 62),Z1305,Z1305⟩,⟨Z2068,Z7031,Z2068,Z2068⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,Z7719,(R u4 Z147 4)⟩,⟨(R u65 Z840 65),(R Z4975 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u63 Z1572 63),(R Z5764 u56 56),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u78 Z2392 78),Z7177,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z322,Z3795,Z322,Z322⟩,⟨(R u53 Z1043 53),(R Z5181 u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6761,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2605,Z7288,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z551 4),(R Z4248 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1172,(R (R Z5413 u56 56) u62 62),Z1172,Z1172⟩,⟨Z1964,Z6928,Z1964,Z1964⟩,⟨(R u117 Z2835 117),Z7450,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z706,(R Z4505 u62 62),Z706,Z706⟩,⟨(R Z1367 u59 59),(R (R Z5577 u56 56) u115 115),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2145,Z7051,Z2145,Z2145⟩,⟨Z3413,Z7578,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,Z7751,(R u68 Z165 68)⟩,⟨Z903,Z5015,Z903,Z903⟩,⟨Z1643,(R (R Z5830 u62 62) u115 115),Z1643,Z1643⟩,⟨(R u63 Z2413 63),Z7198,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1090,Z5229,Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z6819,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7328,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4320 u32 32) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1209,(R (R Z5450 u56 56) u91 91),Z1209,Z1209⟩,⟨Z1998,Z6956,Z1998,Z1998⟩,⟨(R Z2911 u128 128),Z7475,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z722,(R Z4584 u62 62),Z722,Z722⟩,⟨Z1447,(R (R Z5606 u32 32) u62 62),Z1447,Z1447⟩,⟨(R (R Z2183 u105 105) u122 122),Z7086,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3462,Z7602,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3470,Z7619,(R u1 Z10 1)⟩,⟨Z728,(R Z4634 u56 56),Z728,Z728⟩,⟨(R Z1472 u61 61),(R (R Z5613 u32 32) u56 56),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2194,Z7093,Z2194,Z2194⟩⟩,⟨⟨(R u68 Z170 68),Z3671,Z7760,(R u68 Z170 68)⟩,⟨Z915,(R (R Z5027 u62 62) u107 107),Z915,Z915⟩,⟨(R Z1655 u128 128),(R (R (R Z5864 u56 56) u62 62) u115 115),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u63 Z2420 63),Z7204,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1101,(R (R Z5242 u32 32) u115 115),Z1101,Z1101⟩,⟨(R u68 Z1862 68),Z6835,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2707 124),Z7353,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4361 u62 62) u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1215,(R (R Z5471 u62 62) u91 91),Z1215,Z1215⟩,⟨Z2007,Z6967,Z2007,Z2007⟩,⟨(R u57 Z2954 57),Z7486,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7663,(R u65 Z28 65)⟩,⟨Z745,Z4904,Z745,Z745⟩,⟨Z1528,(R (R (R Z5648 u32 32) u56 56) u62 62),Z1528,Z1528⟩,⟨Z2313,Z7125,Z2313,Z2313⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7797,(R u65 Z213 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5089 u32 32) u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1735,Z6545,Z1735,Z1735⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7239,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4115 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1122,(R Z5321 u91 91),Z1122,Z1122⟩,⟨(R u117 Z1909 117),Z6884,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z7399,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4426 u32 32),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1234,(R Z5513 u32 32),Z1234,Z1234⟩,⟨Z2028,Z7009,Z2028,Z2028⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),Z7513,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,Z7694,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z785 78),(R Z4948 u56 56),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1546 78),(R (R Z5721 u56 56) u107 107),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2349 48),Z7148,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z277,Z3775,Z7837,Z277⟩,⟨(R u68 Z1008 68),(R (R Z5125 u32 32) u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7268,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z500,(R Z4176 u56 56),Z500,Z500⟩,⟨Z1156,(R Z5361 u62 62),Z1156,Z1156⟩,⟨Z1948,Z6912,Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z7431,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4455 u32 32) u56 56),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5547 u56 56),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R Z2080 u112 112),Z7040,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3599,Z7730,(R u4 Z154 4)⟩,⟨Z882,(R Z4983 u32 32),Z882,Z882⟩,⟨Z1593,(R (R Z5781 u62 62) u115 115),Z1593,Z1593⟩,⟨(R u48 Z2402 48),Z7185,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z330,Z3803,Z330,Z330⟩,⟨(R u117 Z1062 117),(R Z5206 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),Z6783,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7297,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4263 u32 32),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1178,(R (R Z5427 u56 56) u91 91),Z1178,Z1178⟩,⟨Z1972,Z6936,Z1972,Z1972⟩,⟨Z2892,Z7456,Z2892,Z2892⟩⟩,⟨⟨Z711,Z4524,Z711,Z711⟩,⟨(R Z1418 u60 60),(R Z5590 u32 32),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2155,Z7070,Z2155,Z2155⟩,⟨Z3422,Z7586,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3486,Z7627,(R u1 Z14 1)⟩,⟨Z733,(R Z4673 u115 115),Z733,Z733⟩,⟨Z1487,(R (R (R Z5620 u32 32) u107 107) u115 115),Z1487,Z1487⟩,⟨(R Z2210 u59 59),Z7104,(R Z2210 u59 59),(R Z2210 u59 59)⟩⟩,⟨⟨(R u68 Z174 68),Z3677,Z7769,(R u68 Z174 68)⟩,⟨Z922,(R Z5045 u62 62),Z922,Z922⟩,⟨Z1659,Z6193,Z1659,Z1659⟩,⟨(R (R Z2449 u107 107) u112 112),Z7216,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1107,(R Z5266 u62 62),Z1107,Z1107⟩,⟨Z1871,Z6844,Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z7366,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4372 u32 32),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1219,(R Z5482 u91 91),Z1219,Z1219⟩,⟨Z2011,Z6979,Z2011,Z2011⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7493,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7675,(R u65 Z32 65)⟩,⟨Z749,Z4921,Z749,Z749⟩,⟨(R u78 Z1532 78),(R Z5670 u62 62),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2320 u61 61),Z7130,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨Z225,Z3726,Z7808,Z225⟩,⟨(R u4 Z978 4),(R Z5102 u32 32),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1743,Z6561,Z1743,Z1743⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7248,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4138 u32 32),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1126,(R Z5338 u62 62),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z6892,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7405,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4433 u32 32) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u57 Z1253 57),(R (R Z5519 u32 32) u62 62),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2041 48),Z7018,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3323,Z7522,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3575,Z7702,(R u68 (R u65 Z116 65) 68)⟩,⟨Z792,(R Z4955 u91 91),Z792,Z792⟩,⟨Z1565,(R (R Z5745 u62 62) u115 115),Z1565,Z1565⟩,⟨Z2379,Z7164,Z2379,Z2379⟩⟩,⟨⟨Z301,Z3784,Z7846,Z301⟩,⟨(R u68 Z1015 68),(R Z5153 u56 56),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,Z6749,Z1787,Z1787⟩,⟨Z2581,Z7278,Z2581,Z2581⟩⟩,⟨⟨(R Z540 u91 91),(R Z4195 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1161,(R Z5382 u107 107),Z1161,Z1161⟩,⟨Z1952,Z6917,Z1952,Z1952⟩,⟨Z2806,Z7439,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4463 u32 32) u62 62),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1343,(R (R Z5557 u62 62) u107 107),Z1343,Z1343⟩,⟨(R u57 Z2089 57),Z7044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7562,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,Z7737,(R u4 Z158 4)⟩,⟨Z890,Z4996,Z890,Z890⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5794 u62 62) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u48 Z2406 48),Z7191,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),(R Z5216 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z6789,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2639 u59 59),Z7303,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4298 u56 56),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1182,(R (R Z5433 u32 32) u91 91),Z1182,Z1182⟩,⟨Z1976,Z6941,Z1976,Z1976⟩,⟨Z2901,Z7462,Z2901,Z2901⟩⟩,⟨⟨Z715,(R Z4548 u62 62),Z715,Z715⟩,⟨Z1432,(R (R Z5596 u32 32) u62 62),Z1432,Z1432⟩,⟨Z2160,Z7076,Z2160,Z2160⟩,⟨Z3428,Z7591,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7641,(R u65 Z20 65)⟩,⟨Z737,(R Z4686 u62 62),Z737,Z737⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5627 u32 32) u115 115),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2242,Z7115,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z181 1),Z3684,Z7782,(R u1 Z181 1)⟩,⟨Z938,Z5059,Z938,Z938⟩,⟨(R u65 Z1692 65),Z6313,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7221,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z387,(R Z3966 u62 62),Z387,Z387⟩,⟨Z1114,(R Z5290 u62 62),Z1114,Z1114⟩,⟨(R u53 Z1881 53),Z6853,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2728 53),Z7383,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4413 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1224,(R (R Z5495 u56 56) u91 91),Z1224,Z1224⟩,⟨Z2018,Z6989,Z2018,Z2018⟩,⟨Z3204,Z7497,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3545,Z7683,(R u4 (R u1 Z37 1) 4)⟩,⟨Z753,Z4925,Z753,Z753⟩,⟨Z1537,(R Z5685 u62 62),Z1537,Z1537⟩,⟨Z2330,Z7134,Z2330,Z2330⟩⟩,⟨⟨(R Z250 u14 14),Z3737,Z7819,(R Z250 u14 14)⟩,⟨(R u4 Z986 4),(R Z5115 u32 32),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,Z6721,Z1750,Z1750⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7252,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4150,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1134,(R Z5344 u32 32),Z1134,Z1134⟩,⟨Z1933,Z6904,Z1933,Z1933⟩,⟨(R u53 Z2763 53),Z7412,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4439 u32 32),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1301,Z5532,Z1301,Z1301⟩,⟨Z2060,Z7024,Z2060,Z2060⟩,⟨Z3337,Z7527,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,Z7709,(R u4 Z144 4)⟩,⟨Z811,(R Z4966 u32 32),Z811,Z811⟩,⟨(R u63 Z1569 63),(R (R Z5759 u62 62) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u78 Z2383 78),Z7174,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z315,Z3791,Z315,Z315⟩,⟨(R u53 Z1027 53),(R Z5168 u56 56),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1791,Z6756,Z1791,Z1791⟩,⟨Z2598,Z7283,Z2598,Z2598⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4240 u56 56),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1165,(R Z5404 u56 56),Z1165,Z1165⟩,⟨Z1961,Z6922,Z1961,Z1961⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7447,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4493 u115 115),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1358,(R Z5572 u115 115),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z7048,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,Z7574,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,Z7745,(R u68 Z162 68)⟩,⟨Z897,Z5004,Z897,Z897⟩,⟨Z1637,(R Z5824 u56 56),Z1637,Z1637⟩,⟨(R u48 Z2410 48),Z7195,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1082,Z5223,Z1082,Z1082⟩,⟨(R u4 Z1838 4),Z6808,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2689 u56 56),Z7308,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4308 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z5439 u32 32) u56 56) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1986,Z6946,Z1986,Z1986⟩,⟨Z2908,Z7470,Z2908,Z2908⟩⟩,⟨⟨Z719,(R Z4581 u62 62),Z719,Z719⟩,⟨(R u124 Z1438 124),(R Z5602 u32 32),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2175,Z7083,Z2175,Z2175⟩,⟨Z3445,Z7595,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7648,(R u65 Z24 65)⟩,⟨Z741,(R (R Z4713 u56 56) u62 62),Z741,Z741⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5639 u32 32) u56 56),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u124 Z2284 124),Z7121,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3712,Z7787,(R u65 Z206 65)⟩,⟨Z944,Z5076,Z944,Z944⟩,⟨Z1723,Z6493,Z1723,Z1723⟩,⟨(R u48 Z2458 48),Z7228,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u1 Z398 1),Z4092,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,(R (R Z5305 u62 62) u115 115),Z1118,Z1118⟩,⟨(R u117 Z1900 117),Z6870,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z7389,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4421 u32 32),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1230,(R (R (R Z5504 u56 56) u62 62) u91 91),Z1230,Z1230⟩,⟨Z2024,Z6998,Z2024,Z2024⟩,⟨(R (R Z3208 u125 125) u128 128),Z7502,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,Z7690,(R u68 (R u65 Z63 65) 68)⟩,⟨Z757,(R Z4935 u62 62),Z757,Z757⟩,⟨Z1541,(R (R Z5703 u56 56) u62 62),Z1541,Z1541⟩,⟨(R Z2345 u125 125),Z7140,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u78 Z263 78),Z3756,Z7827,(R u78 Z263 78)⟩,⟨(R u68 Z999 68),(R Z5119 u32 32),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z6728,Z1761,Z1761⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7259,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4167,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1146,(R (R Z5350 u32 32) u62 62),Z1146,Z1146⟩,⟨Z1942,Z6908,Z1942,Z1942⟩,⟨(R u117 Z2783 117),Z7420,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4448 u32 32),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1310,(R Z5542 u107 107),Z1310,Z1310⟩,⟨Z2072,Z7032,Z2072,Z2072⟩,⟨Z3353,Z7536,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3593,Z7720,(R u4 Z149 4)⟩,⟨(R u65 Z843 65),(R Z4977 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 Z1573 63),(R Z5766 u62 62),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u78 Z2393 78),Z7178,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z323,Z3797,Z323,Z323⟩,⟨(R u117 Z1053 117),(R (R Z5185 u62 62) u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6764,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7290,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4254 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1174,(R (R Z5418 u32 32) u91 91),Z1174,Z1174⟩,⟨Z1965,Z6929,Z1965,Z1965⟩,⟨(R u117 Z2836 117),Z7451,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z707,(R Z4506 u62 62),Z707,Z707⟩,⟨Z1394,(R (R Z5579 u62 62) u115 115),Z1394,Z1394⟩,⟨Z2147,Z7057,Z2147,Z2147⟩,⟨Z3415,Z7579,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,Z7754,(R u68 Z166 68)⟩,⟨Z908,(R Z5016 u115 115),Z908,Z908⟩,⟨Z1644,(R (R Z5833 u56 56) u62 62),Z1644,Z1644⟩,⟨(R u63 Z2415 63),Z7199,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1091,(R Z5233 u62 62),Z1091,Z1091⟩,⟨(R u68 Z1854 68),Z6826,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2703 124),Z7329,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1210,(R (R Z5452 u62 62) u91 91),Z1210,Z1210⟩,⟨Z2001,Z6960,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z7476,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z723,(R Z4592 u107 107),Z723,Z723⟩,⟨Z1450,(R (R Z5608 u32 32) u107 107),Z1450,Z1450⟩,⟨(R Z2184 u105 105),Z7087,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3463,Z7603,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34313 ok34313)
