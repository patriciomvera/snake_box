import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s35015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8121131109) (lf 7231970444888118886438) (lf 90117)) (node (lf 52228882882575) (lf 105562042269703) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559227) (lf 8412580087702768582708) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631447) (lf 1022420480646676518) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1384601) (lf 2089087) (lf 1384601) (lf 1384601)) (node (lf 8412526037914533249156) (lf 981890280943468608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 8412697187890150195264) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14026940557) (lf 3522847) (lf 14026940557) (lf 14026940557)) (node (lf 34637770711055) (lf 6862963501421172195358) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107537483) (lf 9372063008604333998182) (lf 6107537483) (lf 6107537483)) (node (lf 8707908163813707907236) (lf 8117414147233648443406) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14564139161) (lf 3490127) (lf 14564139161) (lf 14564139161)) (node (lf 16577405079) (lf 9297996777246626889772) (lf 16577405079) (lf 16577405079)) (node (lf 8191291231262545068174) (lf 1022420479572934678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 7969849208440028119066) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1204359) (lf 8121147495) (lf 8117504244514963456060) (lf 1204359)) (node (lf 105014032031895) (lf 864785695381127212) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356244511) (lf 9371927873127721943092) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711885001) (lf 1130517868027969592) (lf 16711885001) (lf 16711885001))) (node (node (lf 13624270987) (lf 8523817025) (lf 13624270987) (lf 13624270987)) (node (lf 1384489) (lf 1135019265209892940) (lf 1384489) (lf 1384489)) (node (lf 13758931139) (lf 9371909871923351961676) (lf 13758931139) (lf 13758931139)) (node (lf 122609976598687) (lf 8191075021639542636556) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1220629) (lf 3391789) (lf 1220629) (lf 1220629)) (node (lf 1433769) (lf 9371783745845017919518) (lf 1433769) (lf 1433769)) (node (lf 51132458688525) (lf 1022431474018287628) (lf 51132458688525) (lf 51132458688525)) (node (lf 57731273498665) (lf 7231844334202947633172) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 102815008776339) (lf 3293533) (lf 102815008776339) (lf 102815008776339)) (node (lf 94300641436780481642561560) (lf 9371972904725949218860) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1728595) (lf 1130504671874973722) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 7305658338692754096160) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1220741) (lf 8121032793) (lf 8117504250012521594950) (lf 1220741)) (node (lf 2214846481) (lf 1135002772669693998) (lf 2214846481) (lf 2214846481)) (node (lf 17114341567) (lf 9298023806540972556346) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956933029675210) (lf 1022439173821022268) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 25840603766799) (lf 3227913) (lf 25840603766799) (lf 25840603766799)) (node (lf 15637881001) (lf 1117010364392734806) (lf 15637881001) (lf 15637881001)) (node (lf 118211393151171) (lf 9298185947122674466894) (lf 118211393151171) (lf 118211393151171)) (node (lf 6376005665) (lf 7010429358823966933006) (lf 6376005665) (lf 6376005665))) (node (node (lf 10256524826167014998022) (lf 3277113) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 9298086841542593069086) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1130506870092955662) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 6936696430122569564182) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14832378005) (lf 3342697) (lf 14832378005) (lf 14832378005)) (node (lf 136902151184537) (lf 9297996778346138517550) (lf 136902151184537) (lf 136902151184537)) (node (lf 14161584277) (lf 1130506871300915232) (lf 14161584277) (lf 14161584277)) (node (lf 1941713) (lf 7305766425083811184672) (lf 1941713) (lf 1941713)))) (node (node (node (lf 335897) (lf 1040507) (lf 335897) (lf 335897)) (node (lf 11476983971) (lf 1144013270459334708) (lf 11476983971) (lf 11476983971)) (node (lf 35738356260897) (lf 7600977398250670227520) (lf 35738356260897) (lf 35738356260897)) (node (lf 16980353229) (lf 1022438074846249028) (lf 16980353229) (lf 16980353229))) (node (node (lf 7600842263877932630150) (lf 3277077) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 1135032459349426276) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 1892579) (lf 8117261024846317568014) (lf 1892579) (lf 1892579))) (node (node (lf 5972893719) (lf 3195205) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 9372062969021915398174) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644899552838074382) (lf 1022418280415428628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958115) (lf 8117459187627968741398) (lf 1958115) (lf 1958115))) (node (node (lf 18144022454287) (lf 3187075) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1761367) (lf 1044959918857977888) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8191345248612301635616) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 548871) (lf 7852564533) (lf 7969840217733447778360) (lf 548871)) (node (lf 86441664369572614550798350) (lf 864777998933950494) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 8043699249423435006004) (lf 139100906021045) (lf 139100906021045)) (node (lf 8191327264458147414166) (lf 1022425978204897318) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1138699) (lf 115457101795695841518534718) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 1035933476472012864) (lf 56628003282983) (lf 56628003282983)) (node (lf 1597507) (lf 8486529200181396406336) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1022439175968505948) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 6862972508620426952734) (lf 12819226795) (lf 12819226795)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 8117423154432903200782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 50031738707979) (lf 3408215) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577454231) (lf 8412580083304722071596) (lf 16577454231) (lf 16577454231)) (node (lf 8781650092016033906830) (lf 1022425977131155478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941677) (lf 8191291202118238208026) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1335435) (lf 7986798679) (lf 8560262131081817030716) (lf 1335435)) (node (lf 122608365592731) (lf 1026915282100977708) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823350956063) (lf 9371972909123995729972) (lf 69823350956063) (lf 69823350956063)) (node (lf 52233044189211) (lf 1044959920468590648) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1155085) (lf 1024065) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 963883579015348302) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 9298185946023162839116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1004422578034032798) (lf 7969822179145682452492) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1243022085866012676) (lf 3359023) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1417385) (lf 8043645194133278556190) (lf 1417385) (lf 1417385)) (node (lf 51132458639373) (lf 1130525561656688652) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196222757233557544) (lf 7010609506107596963860) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805797013) (lf 3514795) (lf 10805797013) (lf 10805797013)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 16711622837) (lf 16711622837)) (node (lf 1728707) (lf 1022425977399590938) (lf 1728707) (lf 1728707)) (node (lf 1958063) (lf 7010591498306157215776) (lf 1958063) (lf 1958063)))) (node (node (node (lf 122887) (lf 136905775456441) (lf 8191327260602071187536) (lf 122887)) (node (lf 10805829785) (lf 837768495797583924) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 8412643141396086767674) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 1022424880303865918) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 81604190059559036492267526) (lf 3178765) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959808043) (lf 1144031962157006934) (lf 3959808043) (lf 3959808043)) (node (lf 7896134315035445444742) (lf 9372062995410194464846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6241853473) (lf 6936651389728249266190) (lf 6241853473) (lf 6241853473))) (node (node (lf 10671562903) (lf 3440955) (lf 10671562903) (lf 10671562903)) (node (lf 12550824099) (lf 9298122870339612098590) (lf 12550824099) (lf 12550824099)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 7674566193072293806102) (lf 909387) (lf 909387))) (node (node (lf 12684796045) (lf 3457387) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 9150449847353957941294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443449541) (lf 882793496149786656) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 8191210140623480274976) (lf 958563) (lf 958563)))) (node (node (node (lf 1106053) (lf 2089211) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 1026922978548154426) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010401) (lf 9150503900445091135552) (lf 35738222010401) (lf 35738222010401)) (node (lf 1826911) (lf 1022431477910601798) (lf 1826911) (lf 1826911))) (node (node (lf 1140973581) (lf 3211543) (lf 1140973581) (lf 1140973581)) (node (lf 11611234469) (lf 1117019160485757030) (lf 11611234469) (lf 11611234469)) (node (lf 13490512069) (lf 9298194960918998990938) (lf 13490512069) (lf 13490512069)) (node (lf 59930430971973) (lf 6936696425724523053070) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3825475609) (lf 3342661) (lf 3825475609) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 9297942734051098345516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609573945543) (lf 1022424877485293588) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859787) (lf 8191345243114743496726) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121431) (lf 3441021) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222026797) (lf 9372080992216517935150) (lf 35738222026797) (lf 35738222026797)) (node (lf 47834326425623) (lf 1130506871569350692) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7010591500505180471332) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 286739) (lf 16712114357) (lf 7231979464182001549372) (lf 286739)) (node (lf 122606352326811) (lf 1134993976442454046) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953559213) (lf 8486430114392524308532) (lf 12953559213) (lf 12953559213)) (node (lf 9076798001593970114710) (lf 1022439172344627238) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5033271307) (lf 1148555360443678910) (lf 5033271307) (lf 5033271307)) (node (lf 10847144907794660253702) (lf 1135012668140126272) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 69825364353055) (lf 6051171644292049518604) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 12819226767) (lf 6862999530218191224862) (lf 12819226767) (lf 12819226767)) (node (lf 13893197963) (lf 1022407284762116108) (lf 13893197963) (lf 13893197963)) (node (lf 128108608413863) (lf 8117504219226196017166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671579275) (lf 3293529) (lf 10671579275) (lf 10671579275)) (node (lf 1107986675349635222) (lf 8043699245025388494892) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12396576851988690042896) (lf 1022438071759241238) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 6936714450018637217824) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1597603) (lf 2040055) (lf 7969930293024530235454) (lf 1597603)) (node (lf 122608365592719) (lf 1144008872412823596) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216607263) (lf 9372080995515052818484) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608357357895706) (lf 1130511271226540092) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 9887797121270329483268) (lf 3260675) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1384615) (lf 1117005966346223694) (lf 1384615) (lf 1384615)) (node (lf 98530627489893313900199942) (lf 8043744299713359953998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376104025) (lf 7231979437793722482700) (lf 6376104025) (lf 6376104025))) (node (node (lf 12147925139) (lf 3506479) (lf 12147925139) (lf 12147925139)) (node (lf 1581225) (lf 9298023791147809767454) (lf 1581225) (lf 1581225)) (node (lf 121510062301387) (lf 1022401787338113038) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257833) (lf 6936669408524805292054) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403094669) (lf 3506533) (lf 10403094669) (lf 10403094669)) (node (lf 16711622825) (lf 9297969756748374245422) (lf 16711622825) (lf 16711622825)) (node (lf 14430134419) (lf 1130525562596212762) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 8560118000500578123808) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1171591) (lf 1121531563521933528) (lf 1171591) (lf 1171591)) (node (lf 106113677910161) (lf 927840488345157684) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866527) (lf 9371927876426256826426) (lf 140200551866527) (lf 140200551866527)) (node (lf 68725718605901) (lf 1022435875420307518) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 81605370723245044522893318) (lf 3326221) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611234443) (lf 1117012563415990362) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 8486529212276024311894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 729169) (lf 8117243010447808053262) (lf 729169) (lf 729169))) (node (node (lf 118208171532435) (lf 3309885) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834773) (lf 9298140884738121613342) (lf 33538661834773) (lf 33538661834773)) (node (lf 1695823) (lf 1022438071222370318) (lf 1695823) (lf 1695823)) (node (lf 1007659) (lf 8117315072439892623382) (lf 1007659) (lf 1007659))) (node (node (lf 846764701211852940) (lf 3482023) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 8486430111093989425198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443482261) (lf 1130517866417356832) (lf 16443482261) (lf 16443482261)) (node (lf 974931) (lf 8117459193125526880288) (lf 974931) (lf 974931)))) (node (node (node (lf 1646727) (lf 8389500989) (lf 1646727) (lf 1646727)) (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568160) (lf 9150512907644345892928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6376087583) (lf 1022438074980466758) (lf 6376087583) (lf 6376087583))) (node (node (lf 5435957261) (lf 3326231) (lf 5435957261) (lf 5435957261)) (node (lf 12684992677) (lf 1144040758250029158) (lf 12684992677) (lf 12684992677)) (node (lf 14027399365) (lf 9372081016405773746266) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 7969714093854136991758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805780631) (lf 3293511) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 7600869300864496861228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609573945487) (lf 1022438071625023508) (lf 122609573945487) (lf 122609573945487)) (node (lf 1663147) (lf 7231844337501482516506) (lf 1663147) (lf 1663147))) (node (node (lf 52231030448159) (lf 3359103) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860077) (lf 8412553066105004310580) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610110882003) (lf 1022425978070679588) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 7674692301558441803812) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1204357) (lf 2007269) (lf 8191210156016643063868) (lf 1204357)) (node (lf 105014166282383) (lf 810742499852582956) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 9298122882434240004148) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1022421581366280248) (lf 14564384969) (lf 14564384969))) (node (node (lf 11476770955) (lf 8523849849) (lf 11476770955) (lf 11476770955)) (node (lf 11745419427) (lf 981896878013235276) (lf 11745419427) (lf 11745419427)) (node (lf 11953832472922519257092) (lf 9372062987713613070400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202699612367) (lf 8191048000041778364428) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14161207443) (lf 3260711) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 9297969747952281223198) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 1022420478901846028) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 6051252713483388846100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14698111123) (lf 3473755) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023605) (lf 9298086849239174463532) (lf 66524816023605) (lf 66524816023605)) (node (lf 14027448465) (lf 1022405086678351898) (lf 14027448465) (lf 14027448465)) (node (lf 7449927759) (lf 7969732118148251156512) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 172037) (lf 16577781975) (lf 8191345265104976052286) (lf 172037)) (node (lf 8191210140627843104910) (lf 864786795026972718) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 8043645209526441345082) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350171) (lf 1130517868296405052) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 13758505101) (lf 3547567) (lf 13758505101) (lf 13758505101)) (node (lf 12416524453) (lf 1144027564110495822) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 9371909873022863589454) (lf 118210990497987) (lf 118210990497987)) (node (lf 6376071249) (lf 8560262104693537964044) (lf 6376071249) (lf 6376071249))) (node (node (lf 1253525) (lf 3473717) (lf 1253525) (lf 1253525)) (node (lf 3959857203) (lf 7896134291938117009438) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323589) (lf 1022407284896333838) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 7674539171474529533974) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14832328845) (lf 3457383) (lf 14832328845) (lf 14832328845)) (node (lf 136902151184565) (lf 7896044228741662457902) (lf 136902151184565) (lf 136902151184565)) (node (lf 14564352197) (lf 1022408385615937568) (lf 14564352197) (lf 14564352197)) (node (lf 1958121) (lf 7969840204539308245024) (lf 1958121) (lf 1958121)))) (node (node (node (lf 139271) (lf 1121531562716496056) (lf 139271) (lf 139271)) (node (lf 2617548835) (lf 1035926879402246196) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 9371981919621785370682) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353243) (lf 1044959920871243838) (lf 16980353243) (lf 16980353243))) (node (node (lf 113810124955787) (lf 3260687) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550758563) (lf 1144034161180262490) (lf 12550758563) (lf 12550758563)) (node (lf 5973286983) (lf 9298194958719975735382) (lf 5973286983) (lf 5973286983)) (node (lf 12986931216839938277408) (lf 7010456380421731205134) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 9298185920734395400222) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232238784527) (lf 1022405086275698708) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 8191201127926667378710) (lf 1941731) (lf 1941731))) (node (node (lf 990895282450497676) (lf 3506547) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911211163) (lf 9298122879135705120814) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098999269854691476) (lf 1022438072430329888) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 679987) (lf 8191291205416773091360) (lf 679987) (lf 679987)))) (node (node (node (lf 1646725) (lf 1139548161054703804) (lf 1646725) (lf 1646725)) (node (lf 99517413531813) (lf 927847085414924352) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 8412679173491640680512) (lf 12953575609) (lf 12953575609)) (node (lf 8523604047) (lf 1130522267685158992) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187983) (lf 3277083) (lf 1187983) (lf 1187983)) (node (lf 15906349229) (lf 1144050653854679160) (lf 15906349229) (lf 15906349229)) (node (lf 15638077641) (lf 9298276031209849946212) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 7674674275065304383502) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12416393365) (lf 3490125) (lf 12416393365) (lf 12416393365)) (node (lf 12819308711) (lf 7084387488397454164012) (lf 12819308711) (lf 12819308711)) (node (lf 122609439694991) (lf 1022405086409916438) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693645) (lf 8191075029336124031002) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870927) (lf 3473791) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 7527136372163099492404) (lf 68723570810925) (lf 68723570810925)) (node (lf 135804653084887) (lf 1022438072698765348) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 8191210142822503530532) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 155653) (lf 8121131061) (lf 8191201136722760400934) (lf 155653)) (node (lf 52231030431767) (lf 138547525812229) (lf 52231030431767) (lf 52231030431767)) (node (lf 139101174472891) (lf 9150449850652492824628) (lf 139101174472891) (lf 139101174472891)) (node (lf 118211661586583) (lf 1130506871703568422) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1646745) (lf 8523735135) (lf 1646745) (lf 1646745)) (node (lf 8412526040113556504708) (lf 1026926277083037760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559201) (lf 9150566950839874437184) (lf 12953559201) (lf 12953559201)) (node (lf 52232909938719) (lf 1022438076188426328) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1319057) (lf 3178785) (lf 1319057) (lf 1319057)) (node (lf 11142328850567594852390) (lf 7084324430306089467934) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6107553867) (lf 9372081023002843512934) (lf 6107553867) (lf 6107553867)) (node (lf 9003056068993060733092) (lf 8191201123528620867598) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1269787) (lf 3539279) (lf 1269787) (lf 1269787)) (node (lf 12819259543) (lf 9371783753541599313964) (lf 12819259543) (lf 12819259543)) (node (lf 8781587041621250719886) (lf 1130506870629826582) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941733) (lf 8117423161029972967450) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1335431) (lf 8121147479) (lf 8191291220809935880252) (lf 1335431)) (node (lf 122606218076311) (lf 864785695515344940) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823350956091) (lf 8486529193584326639668) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711884953) (lf 1022435875017654328) (lf 16711884953) (lf 16711884953))) (node (node (lf 11476885643) (lf 1040449) (lf 11476885643) (lf 11476885643)) (node (lf 2751782949) (lf 1135019265344110668) (lf 2751782949) (lf 2751782949)) (node (lf 15369543875) (lf 9150566957436944203852) (lf 15369543875) (lf 15369543875)) (node (lf 140202699579551) (lf 6936714439023520940044) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10182836929063844724740) (lf 3440941) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581231) (lf 7527136360068471586846) (lf 1581231) (lf 1581231)) (node (lf 51132727140421) (lf 1022435872064864268) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 8191075026037589147668) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 102815008776331) (lf 3318163) (lf 102815008776331) (lf 102815008776331)) (node (lf 12953526453) (lf 9371981911925203976236) (lf 12953526453) (lf 12953526453)) (node (lf 6107619411) (lf 1022421579353014298) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 7969741125347505913888) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1351813) (lf 8121032761) (lf 8117540278809540624454) (lf 1351813)) (node (lf 4362346527) (lf 1144009971790233646) (lf 4362346527) (lf 4362346527)) (node (lf 140200686117039) (lf 9371810782835944980538) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956933029675162) (lf 1130525564877914172) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 43432789811215) (lf 3260681) (lf 43432789811215) (lf 43432789811215)) (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 9298194954321929224270) (lf 127007486173379) (lf 127007486173379)) (node (lf 778273) (lf 7231790287708884205582) (lf 778273) (lf 778273))) (node (node (lf 84023517438318590189256710) (lf 3309881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 9371873817837565493278) (lf 1532083) (lf 1532083)) (node (lf 130306960629901) (lf 1022421578547707918) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 7010483406417541988374) (lf 893027) (lf 893027))) (node (node (lf 12684894349) (lf 3359083) (lf 12684894349) (lf 12684894349)) (node (lf 9150449853405299277976) (lf 9371783754641110941742) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832836805) (lf 1022421579755667488) (lf 14832836805) (lf 14832836805)) (node (lf 1908945) (lf 7674701306558673305632) (lf 1908945) (lf 1908945)))) (node (node (node (lf 598041) (lf 1007707) (lf 598041) (lf 598041)) (node (lf 12013887651) (lf 864793391962521658) (lf 12013887651) (lf 12013887651)) (node (lf 35738356228129) (lf 7896125303430559924288) (lf 35738356228129) (lf 35738356228129)) (node (lf 1810637) (lf 1022439174357893188) (lf 1810637) (lf 1810637))) (node (node (lf 7600842271574581174406) (lf 3293461) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11068532865973856059428) (lf 1135032459483644004) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5973352521) (lf 8486529214475047567450) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 8191048001141289992206) (lf 1859779) (lf 1859779))) (node (node (lf 2214797333) (lf 3227973) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 9372080983420424912926) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858300615) (lf 1022420479438716948) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056431) (lf 7969930271034297679894) (lf 2056431) (lf 2056431))) (node (node (lf 34636831121435) (lf 3219847) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227823600260169882) (lf 9371981913024715604014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232775721031) (lf 1022408385884373028) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8560289137286418513952) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155659) (lf 16980582645) (lf 8560136028093227171896) (lf 155659)) (node (lf 88521357615255) (lf 927828393717252126) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107373) (lf 9150503893848021368884) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 1022431475763118118) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1006739467) (lf 140204310257855) (lf 1006739467) (lf 1006739467)) (node (lf 10846892702916925472774) (lf 1116998269630611520) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 1044959922884509788) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1543675923) (lf 3178789) (lf 1543675923) (lf 1543675923)) (node (lf 11745452175) (lf 7084333437505344225310) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798918) (lf 8191210130727875624974) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10404224882845061103626) (lf 3424599) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855785096216887446) (lf 9150449846254446313516) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1712209) (lf 1022431474689376278) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 8191327230915257237530) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1597579) (lf 17114800375) (lf 7674728344649111994430) (lf 1597579)) (node (lf 105014031999119) (lf 1135001673023848492) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 9371981916323250487348) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909905995) (lf 1022421581634715708) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 42334217707533) (lf 991297) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046766629) (lf 981897977524863054) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9298276018015710412876) (lf 1630279) (lf 1630279)) (node (lf 1144036915530088606) (lf 8560117989505461846028) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1243022086067363844) (lf 3408175) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12953428113) (lf 8412580075608140677150) (lf 12953428113) (lf 12953428113)) (node (lf 100344827939109294114947140) (lf 1044959917515800588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257893) (lf 8191201126827155750932) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805797005) (lf 3375461) (lf 10805797005) (lf 10805797005)) (node (lf 12953526441) (lf 6862999539014284247086) (lf 12953526441) (lf 12953526441)) (node (lf 1728659) (lf 1022431474957811738) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 7231952427191074488352) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 188423) (lf 136905641238713) (lf 8191345275000580702288) (lf 188423)) (node (lf 10805829777) (lf 864790093427638324) (lf 10805829777) (lf 10805829777)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 1022425979815510078) (lf 1810525) (lf 1810525))) (node (node (lf 81605370651179753903570950) (lf 3195149) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11745468587) (lf 1026940570734198874) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 9372081009808703979598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 761937) (lf 7010438366023221690382) (lf 761937) (lf 761937))) (node (node (lf 118208171548823) (lf 3473723) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 9371909846634584522782) (lf 12550824083) (lf 12550824083)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 7969714098252183502870) (lf 909355) (lf 909355))) (node (node (lf 14832279693) (lf 3506539) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 9298023799943902789678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564237461) (lf 1022425977802244128) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 8560145022098342395936) (lf 958547) (lf 958547)))) (node (node (node (lf 1187975) (lf 2056411) (lf 1187975) (lf 1187975)) (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 9298077853035035983936) (lf 4362575929) (lf 4362575929)) (node (lf 6376087639) (lf 1130517868967493702) (lf 6376087639) (lf 6376087639))) (node (node (lf 2214731791) (lf 3227927) (lf 2214731791) (lf 2214731791)) (node (lf 12684992683) (lf 1135033558861054054) (lf 12684992683) (lf 12684992683)) (node (lf 14027399367) (lf 9371981937213971415130) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 7010483402019495477262) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5972959257) (lf 3162439) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 9371729710346070769708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131405666967751) (lf 1022425976996937748) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859755) (lf 8560280124589605617686) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165847) (lf 3473789) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232641372183) (lf 1022421580024102948) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 7231952429390097743908) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548899) (lf 16980549861) (lf 7674701321951836094524) (lf 548899)) (node (lf 88521357582479) (lf 1134993976576671774) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123837) (lf 9150512901047276126260) (lf 16980123837) (lf 16980123837)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753))) (node (node (lf 1812062219) (lf 1148555360443547838) (lf 1812062219) (lf 1812062219)) (node (lf 11745435815) (lf 1135012668274344000) (lf 11745435815) (lf 11745435815)) (node (lf 14161600707) (lf 9298194946625347829824) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 7231763265011608305676) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 7084360459103108497438) (lf 16040583343) (lf 16040583343)) (node (lf 14698504387) (lf 1130493675819008012) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 8191291195521168441358) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12550660251) (lf 3359067) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974287171734) (lf 9298077842039919706156) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14027448525) (lf 1022439171270885398) (lf 14027448525) (lf 14027448525)) (node (lf 16980484269) (lf 7010501426313609642016) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 8117504245614475083838) (lf 7158066364012550996100)) (node (lf 7010483411371519295630) (lf 810743599498428462) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11732417495893935505438) (lf 7527136375461634375738) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584816600607743361050) (lf 1022425979681292348) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 11610988683) (lf 3326211) (lf 11610988683) (lf 11610988683)) (node (lf 12416524455) (lf 1135020364721520718) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 8412679181188222074958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376104017) (lf 8191210129628363997196) (lf 6376104017) (lf 6376104017))) (node (node (lf 1220755) (lf 3522863) (lf 1220755) (lf 1220755)) (node (lf 1581201) (lf 9371810767442782191646) (lf 1581201) (lf 1581201)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016101) (lf 7010456384819777716246) (lf 16712016101) (lf 16712016101))) (node (node (lf 12684845205) (lf 3539301) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 7084387489496965791790) (lf 16711622809) (lf 16711622809)) (node (lf 14698569923) (lf 1044959918455324698) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 7010609512704666730528) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1237127) (lf 1121531563521933496) (lf 1237127) (lf 1237127)) (node (lf 12953329817) (lf 963869285364187188) (lf 12953329817) (lf 12953329817)) (node (lf 12819226783) (lf 8486529196882861523002) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 1130524465500487742) (lf 8389369933) (lf 8389369933))) (node (node (lf 96217938927759) (lf 3162383) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452195) (lf 1135026961791287386) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 9150611998930776129622) (lf 1646665) (lf 1646665)) (node (lf 5973352481) (lf 8191029986742780477454) (lf 5973352481) (lf 5973352481))) (node (node (lf 14429642899) (lf 3309887) (lf 14429642899) (lf 14429642899)) (node (lf 29140480991253) (lf 9371927861033094037534) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523139655) (lf 1022439170734014478) (lf 44535523139655) (lf 44535523139655)) (node (lf 614443) (lf 7969822184643240591382) (lf 614443) (lf 614443))) (node (node (lf 990879889287708812) (lf 3359091) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105016045559987) (lf 9298086850338686091310) (lf 105016045559987) (lf 105016045559987)) (node (lf 16443285653) (lf 1022435873407041568) (lf 16443285653) (lf 16443285653)) (node (lf 974899) (lf 8191246169420499304480) (lf 974899) (lf 974899)))) (node (node (node (lf 1187973) (lf 8389369917) (lf 1187973) (lf 1187973)) (node (lf 88255274414894044227608580) (lf 1144016568994218042) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421881) (lf 9298086860234290741312) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376054863) (lf 1022439174492110918) (lf 6376054863) (lf 6376054863))) (node (node (lf 5436088337) (lf 3162395) (lf 5436088337) (lf 5436088337)) (node (lf 11611185293) (lf 1135043454465704056) (lf 11611185293) (lf 11611185293)) (node (lf 14564270277) (lf 9150621013826612281444) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 8117288046444081840142) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12416393367) (lf 3342663) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 9150395803058917769260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131405666967695) (lf 1022439171136667668) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023323630321834) (lf 7674566195271317061658) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 17044242358287) (lf 3383707) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977645) (lf 9150422829054728552500) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311441748167) (lf 1022431475628900388) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 7231979450987862016036) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1335429) (lf 16443547829) (lf 8560145037491505184828) (lf 1335429)) (node (lf 122606352326799) (lf 810742499986800684) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 9371909858729212428340) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16711885015) (lf 1022424879901212728) (lf 16711885015) (lf 16711885015))) (node (node (lf 13624254603) (lf 1040509) (lf 13624254603) (lf 13624254603)) (node (lf 15503515811) (lf 1026932874287022156) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 9372081002112122585152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245034143) (lf 6051252709085342334988) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013756563) (lf 3309863) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 7084387480700872769566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 1022421578413490188) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 6789122476433113088020) (lf 1908841) (lf 1908841))) (node (node (lf 12550627467) (lf 3490139) (lf 12550627467) (lf 12550627467)) (node (lf 11511056563710483300376) (lf 9298140892434703007788) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14027432137) (lf 1130491477735243802) (lf 14027432137) (lf 14027432137)) (node (lf 7449927727) (lf 8191093047033168429088) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 303109) (lf 2023655) (lf 8191246189211708604484) (lf 303109)) (node (lf 8191210140627843072142) (lf 1026916381478387758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117051) (lf 8412580091001303466042) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066907) (lf 1022435875286089788) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (node (lf 15637749925) (lf 981902375571374166) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 9298140911126400680014) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 8191345237617185357836) (lf 778329) (lf 778329))) (node (node (lf 1482901) (lf 3178809) (lf 1482901) (lf 1482901)) (node (lf 1482931) (lf 8043708244528061857822) (lf 1482931) (lf 1482931)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 8117261029244364079126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14832607387) (lf 3178857) (lf 14832607387) (lf 14832607387)) (node (lf 136901614280873) (lf 8043618181331607306286) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564352149) (lf 1022418281220735008) (lf 14564352149) (lf 14564352149)) (node (lf 1958097) (lf 8117414157129253093408) (lf 1958097) (lf 1958097)))) (node (node (node (lf 204817) (lf 1121530463204868280) (lf 204817) (lf 204817)) (node (lf 11208532131) (lf 1135006071070359604) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 9298276008120105762874) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1810651) (lf 1022425980218163268) (lf 1810651) (lf 1810651))) (node (node (lf 113811198828687) (lf 3178773) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 7047028807) (lf 9371981935014948159574) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 7231817309306648477710) (lf 827491) (lf 827491))) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 9298194927933650157598) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232104501263) (lf 1130491477332590612) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429))) (node (node (lf 990895282853150860) (lf 3539315) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227824150620029098) (lf 9371909855430677545006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1098997070428668052) (lf 1130524463487221792) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 111830139851395718072385586) (lf 8117540257918819696672) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1253521) (lf 1139548161054572732) (lf 1253521) (lf 1253521)) (node (lf 125906229502117) (lf 963875882299736128) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389089) (lf 9150548936441364922432) (lf 106115691389089) (lf 106115691389089)) (node (lf 6375989279) (lf 1022438075651555408) (lf 6375989279) (lf 6375989279))) (node (node (lf 14026940559) (lf 3408159) (lf 14026940559) (lf 14026940559)) (node (lf 15906218125) (lf 1144052852743716988) (lf 15906218125) (lf 15906218125)) (node (lf 15638143177) (lf 9372063007504822370404) (lf 15638143177) (lf 15638143177)) (node (lf 130307497435301) (lf 7010609502809062080526) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14563877013) (lf 3408207) (lf 14563877013) (lf 14563877013)) (node (lf 12819308695) (lf 7600896322462261133356) (lf 12819308695) (lf 12819308695)) (node (lf 122609439662223) (lf 1130491477466808342) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 7010609509406131847194) (lf 7315693613) (lf 7315693613))) (node (node (lf 52228882915343) (lf 3506559) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658630518499585720364) (lf 7600923348458071916596) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122610110881943) (lf 1022439172210409508) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 8191246171619522560036) (lf 9224480056518695862450) (lf 9224480056518695862450)))))) (node (node (node (node (node (lf 286725) (lf 8389566565) (lf 7010609525898806263864) (lf 286725)) (node (lf 52231030431759) (lf 138547391594503) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399665325) (lf 9298023803242437673012) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976533143) (lf 1022421580158320678) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1646761) (lf 8523735103) (lf 1646761) (lf 1646761)) (node (lf 8412526040113757855876) (lf 1026926277217255488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526433) (lf 9298140903429819285568) (lf 12953526433) (lf 12953526433)) (node (lf 69825364451407) (lf 1022439175700070488) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14027071633) (lf 3211553) (lf 14027071633) (lf 14027071633)) (node (lf 11142328850567594852366) (lf 9297933719155262193694) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 9003074083391570215076) (lf 7305766415188206534670) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (node (lf 12013854871) (lf 7527136367765052981292) (lf 12013854871) (lf 12013854871)) (node (lf 8781650092566125297806) (lf 1130507970141470742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072813) (lf 8191210137324945391642) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1597575) (lf 8523800679) (lf 8117540273311982485564) (lf 1597575)) (node (lf 105014032031887) (lf 927836090298646572) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 9150611980239078457396) (lf 35738356146207) (lf 35738356146207)) (node (lf 1117012018962432152) (lf 1022438074040942648) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 13624369291) (lf 1024121) (lf 13624369291) (lf 13624369291)) (node (lf 3825541159) (lf 1144026464464650316) (lf 3825541159) (lf 3825541159)) (node (lf 15369576645) (lf 9298140910026889052236) (lf 15369576645) (lf 15369576645)) (node (lf 140202699514015) (lf 7010501415318493364236) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1243006692703223812) (lf 3457325) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1433745) (lf 7600923336363444011038) (lf 1433745) (lf 1433745)) (node (lf 44535388872717) (lf 1022438071088152588) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 7010501419716539875348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 9298276000423524368428) (lf 12416622761) (lf 12416622761)) (node (lf 1761491) (lf 1130507970409906202) (lf 1761491) (lf 1761491)) (node (lf 2089199) (lf 8191102054232423186464) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1613957) (lf 8120901689) (lf 8191345269503022563398) (lf 1613957)) (node (lf 4362346513) (lf 1144009971924451374) (lf 4362346513) (lf 4362346513)) (node (lf 140200686117023) (lf 9298077849736501100602) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956933029609626) (lf 1044959920737026108) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 43433863553039) (lf 3293449) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154485291) (lf 1135024762902249558) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044291) (lf 9371981930616901648462) (lf 127008023044291) (lf 127008023044291)) (node (lf 6241853521) (lf 5682272792713718054926) (lf 6241853521) (lf 6241853521))) (node (node (lf 10256777027746147745798) (lf 3359035) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466531) (lf 8043744273325080887326) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132676) (lf 1130507969604599822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 7231844335302459260950) (lf 893003) (lf 893003))) (node (node (lf 14832377997) (lf 3391851) (lf 14832377997) (lf 14832377997)) (node (lf 1531963) (lf 7527136368864564609070) (lf 1531963) (lf 1531963)) (node (lf 16443482329) (lf 1130507970812559392) (lf 16443482329) (lf 16443482329)) (node (lf 130857723298000) (lf 7969849211738563002400) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 598057) (lf 1007675) (lf 598057) (lf 598057)) (node (lf 1351717) (lf 864793392096739386) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 8043699256020504772672) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 1130525565414785092) (lf 2072797) (lf 2072797))) (node (node (lf 7600842271574514024582) (lf 3326229) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11068532865973856059404) (lf 1144039658604183652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047094345) (lf 9298185953719744233562) (lf 7047094345) (lf 7047094345)) (node (lf 1859747) (lf 6051252710184853962766) (lf 1859747) (lf 1859747))) (node (node (lf 3825410069) (lf 3260741) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 6641611587432091074604) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609573945547) (lf 1130506870495608852) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958091) (lf 8191291199919214952470) (lf 1958091) (lf 1958091))) (node (node (lf 52229017165851) (lf 3375485) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 52232775720983) (lf 1022418281489170468) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 7010510435711887654948) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 286731) (lf 16712114405) (lf 7231979461982978293816) (lf 286731)) (node (lf 88521357615247) (lf 1035914784774340638) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091067) (lf 9298077846437966217268) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1812045835) (lf 140203773386943) (lf 1812045835) (lf 1812045835)) (node (lf 88859811084653856798556166) (lf 1116998268757737479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 9298185939426093072448) (lf 13356277955) (lf 13356277955)) (node (lf 52232641437727) (lf 1044959923018727518) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812111379) (lf 3195173) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 9297942726354516951070) (lf 12819226791) (lf 12819226791)) (node (lf 13893198019) (lf 1022401787203895308) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798886) (lf 7305793436785970806798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10404368998033136959498) (lf 3473751) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 9298023798844391161900) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 44535523156041) (lf 1130517865746268182) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 8191345245313766752282) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335443) (lf 16712130791) (lf 7969876249829001691198) (lf 1335443)) (node (lf 122606218043535) (lf 1135001673158066220) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705583) (lf 9298276004821570879540) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 1130507972691607612) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 9887652990688889487364) (lf 1729451534465302592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7046897705) (lf 1026933973798649934) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 9372062994310682837068) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144036915530023070) (lf 7674692288364302270476) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10268876947) (lf 3440943) (lf 10268876947) (lf 10268876947)) (node (lf 1581229) (lf 8486367051903113101342) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947084) (lf 1022398488803180558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016103) (lf 7231979442191768993812) (lf 16712016103) (lf 16712016103))) (node (node (lf 12684894363) (lf 3424613) (lf 12684894363) (lf 12684894363)) (node (lf 12953526425) (lf 7084360467899201519662) (lf 12953526425) (lf 12953526425)) (node (lf 14698602707) (lf 1022438072027676698) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 7969822190140798730272) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 319495) (lf 136905641107641) (lf 8191345279398627213400) (lf 319495)) (node (lf 12953329823) (lf 864790093561856052) (lf 12953329823) (lf 12953329823)) (node (lf 105015911243935) (lf 9150548933142830039098) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241869901) (lf 1022431477373730878) (lf 6241869901) (lf 6241869901))) (node (node (lf 81605370723237347941498886) (lf 3244301) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11611234467) (lf 1026940570868416602) (lf 11611234467) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 9298140915524447191126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241787937) (lf 7231799294908138962958) (lf 6241787937) (lf 6241787937))) (node (node (lf 14429659287) (lf 3506491) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 8412697169198452523038) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 1022435872199081998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 8117288050842128351254) (lf 811083) (lf 811083))) (node (node (lf 14832607381) (lf 3539307) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 9371810776238875213870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443449493) (lf 1130512368859136032) (lf 16443449493) (lf 16443449493)) (node (lf 958515) (lf 8191237162221244547104) (lf 958515) (lf 958515)))) (node (node (node (lf 1253511) (lf 2056379) (lf 1253511) (lf 1253511)) (node (lf 88253503491431971867082756) (lf 1135009369605242938) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575905) (lf 9371864829330008408128) (lf 4362575905) (lf 4362575905)) (node (lf 6376087631) (lf 1022435875957178438) (lf 6376087631) (lf 6376087631))) (node (node (lf 5435957263) (lf 3277079) (lf 5435957263) (lf 5435957263)) (node (lf 11611234445) (lf 1135033558995271782) (lf 11611234445) (lf 11611234445)) (node (lf 14564270279) (lf 9298276025712291807322) (lf 14564270279) (lf 14564270279)) (node (lf 59930162274341) (lf 7231844330904412749838) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5973155865) (lf 3211591) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 6862999537914772619308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858267791) (lf 1022431474555158548) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056395) (lf 6936696432321592819738) (lf 2056395) (lf 2056395))) (node (node (lf 34636831121423) (lf 3506557) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 7527109350565335220276) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215151174) (lf 1022424878559035428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 7010609514903689986084) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072821) (lf 7969849227131725791292) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 1144001175697211422) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058221) (lf 9298086853637220974644) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 1022420481854636088) (lf 8120901719) (lf 8120901719))) (node (node (lf 9597722763) (lf 1148555359906676926) (lf 9597722763) (lf 9597722763)) (node (lf 127005338443943) (lf 1144019867394883648) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 9371981922920320254016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 7969633027961332547596) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 16040452239) (lf 8412526032412612132894) (lf 16040452239) (lf 16040452239)) (node (lf 14698504331) (lf 1022408384273760268) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394310) (lf 8191345238716696985614) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14698143899) (lf 3391835) (lf 14698143899) (lf 14698143899)) (node (lf 1107989973884518550) (lf 8412643133699505373228) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 114912858316945) (lf 1130525562327777302) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906480301) (lf 7231862355198526914592) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1089541) (lf 17114783959) (lf 8191291221909447508030) (lf 1089541)) (node (lf 8191075032088930599054) (lf 837765197128482862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 7600923351756606799930) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825607806998102042) (lf 1130512370738184252) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 13758472331) (lf 3416479) (lf 13758472331) (lf 13758472331)) (node (lf 15637749927) (lf 1135020364855738446) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9150548944137946316878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778333) (lf 8191237151226128269324) (lf 778333) (lf 778333))) (node (node (lf 12147925139) (lf 3375413) (lf 12147925139) (lf 12147925139)) (node (lf 864786797510852752) (lf 8043699237328807100446) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 121509793849485) (lf 720654013959503886) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638241481) (lf 7231817313704694988822) (lf 15638241481) (lf 15638241481))) (node (node (lf 14832328853) (lf 3359079) (lf 14832328853) (lf 14832328853)) (node (lf 106115288703145) (lf 7527109347266800336942) (lf 106115288703145) (lf 106115288703145)) (node (lf 14698569875) (lf 1022407286104293408) (lf 14698569875) (lf 14698569875)) (node (lf 16040714415) (lf 7231970441589584003104) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1368199) (lf 1121531563521802424) (lf 1368199) (lf 1368199)) (node (lf 864779649745617040) (lf 1026919680013271092) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325167) (lf 9298185936127558189114) (lf 17114325167) (lf 17114325167)) (node (lf 1567320846287716428) (lf 1022439173955239998) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 113810124972175) (lf 3211535) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550791339) (lf 1135026961925505114) (lf 12550791339) (lf 12550791339)) (node (lf 4899528773) (lf 9298185951520720978006) (lf 4899528773) (lf 4899528773)) (node (lf 729121) (lf 5903651735997144842254) (lf 729121) (lf 729121))) (node (node (lf 14429708439) (lf 3350935) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286629) (lf 8486529181489698734110) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784583) (lf 1044959917650018318) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 7010609507207108591638) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 990895282853200020) (lf 3424627) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559963) (lf 9371873826633658515502) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098999269854691524) (lf 1130522264463933472) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811091) (lf 7969930276531855818784) (lf 811091) (lf 811091)))) (node (node (node (lf 1253509) (lf 114852565098911132447113276) (lf 1253509) (lf 1253509)) (node (lf 99517413499043) (lf 918839886025949248) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575613) (lf 9371873836529263165504) (lf 12953575613) (lf 12953575613)) (node (lf 8523604055) (lf 1044959921408114758) (lf 8523604055) (lf 8523604055))) (node (node (lf 9731956877) (lf 3195163) (lf 9731956877) (lf 9731956877)) (node (lf 15906218149) (lf 1135043454599921784) (lf 15906218149) (lf 15906218149)) (node (lf 15638012101) (lf 9298194966416557129828) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 8191075022739054264334) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14563877015) (lf 3375437) (lf 14563877015) (lf 14563877015)) (node (lf 12819308723) (lf 9297969755648862617644) (lf 12819308723) (lf 12819308723)) (node (lf 122609439695047) (lf 1044959918052671508) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 7969714100451206758426) (lf 1941613) (lf 1941613))) (node (node (lf 34636696870935) (lf 3408255) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723839311925) (lf 9297996781644673400884) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311441748119) (lf 1130517866685792292) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 7674701308757696561188) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1597573) (lf 2007221) (lf 7305793462074738245692) (lf 1597573)) (node (lf 122608365609119) (lf 837764097616855084) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 1022425979412856888) (lf 14564384921) (lf 14564384921))) (node (node (lf 10403045515) (lf 8523849793) (lf 10403045515) (lf 10403045515)) (node (lf 15503581351) (lf 1035940073541779532) (lf 15503581351) (lf 15503581351)) (node (lf 11953940561512800755716) (lf 9150548943038434689100) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202699612319) (lf 7010483400919983849484) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161240211) (lf 3326247) (lf 14161240211) (lf 14161240211)) (node (lf 12953444525) (lf 9150422816960100646942) (lf 12953444525) (lf 12953444525)) (node (lf 51132458688581) (lf 1022424876948422668) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500755045) (lf 6936696429023057936404) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14698111115) (lf 3539291) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 9150611975841031946284) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14027432081) (lf 1022407285701640218) (lf 14027432081) (lf 14027432081)) (node (lf 8523735119) (lf 8560027928508030550048) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 565253) (lf 2023639) (lf 8191291225207982391364) (lf 565253)) (node (lf 1318945) (lf 1026916381612605486) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 8486367067296275890234) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 1130522266342981692) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046280383705464964) (lf 3178761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515689) (lf 1026938371845161046) (lf 1515689) (lf 1515689)) (node (lf 127007486189767) (lf 9371927887421373104206) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376071201) (lf 5534689832924518449166) (lf 6376071201) (lf 6376071201))) (node (node (lf 1237015) (lf 3211577) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 8412643126002923978782) (lf 12550840499) (lf 12550840499)) (node (lf 121510062301325) (lf 1022418280012775438) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016073) (lf 8191048005539336503318) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805747853) (lf 3211625) (lf 10805747853) (lf 10805747853)) (node (lf 136901614280857) (lf 8412553062806469427246) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832787653) (lf 1130504672277626912) (lf 14832787653) (lf 14832787653)) (node (lf 15906709713) (lf 8191201133424225517600) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 335889) (lf 2056315) (lf 335889) (lf 335889)) (node (lf 11476967587) (lf 1135006071204577332) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 9372062984415078187066) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 1022431477776384068) (lf 14832853197) (lf 14832853197))) (node (node (lf 6420178585566483398790) (lf 3195157) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 9298276023513268551766) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 7305604285601620901902) (lf 843875) (lf 843875))) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 9371981904228622581790) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465414) (lf 1022407285298987028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 8117423158830949711894) (lf 1941707) (lf 1941707))) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8486529190285791756334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1098999269451923604) (lf 1022439171941974048) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023669) (lf 8191327234213792120864) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1384593) (lf 1139548160517701820) (lf 1384593) (lf 1384593)) (node (lf 6641602578041397330052) (lf 963875882433953856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575585) (lf 9298122889031309770816) (lf 12953575585) (lf 12953575585)) (node (lf 8523603999) (lf 1022439175163199568) (lf 8523603999) (lf 8523603999))) (node (node (lf 10805715085) (lf 3473695) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 1144052852877934716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 9372081021903331885156) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 7305757407988951777294) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12416458905) (lf 3440975) (lf 12416458905) (lf 12416458905)) (node (lf 16577454265) (lf 8412553061706957799468) (lf 16577454265) (lf 16577454265)) (node (lf 131406606491791) (lf 1022407285433204758) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501005) (lf 8117414153830718210074) (lf 8389501005) (lf 8389501005))) (node (node (lf 52231030431771) (lf 3539327) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557187765) (lf 7896071253637961613364) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311441649815) (lf 1130525563267301412) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7969930278730879074340) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 90119) (lf 8389566517) (lf 7231970454783723536440) (lf 90119)) (node (lf 86441664369572614550798358) (lf 810734803405406238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 9371810779537410097204) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1022424878693253158) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7379454317793767374980) (lf 8523604031) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1368103) (lf 1035933476337795136) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 9371927879724791709760) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 52232909873183) (lf 1044959922616074328) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1712273) (lf 3244321) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 9371720695450234617886) (lf 11745452199) (lf 11745452199)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 7969849201842958352398) (lf 1892455) (lf 1892455))) (node (node (lf 50031738740763) (lf 3244369) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819161239) (lf 8043645201829859950636) (lf 12819161239) (lf 12819161239)) (node (lf 8781650092566125265038) (lf 1022424877619511318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941709) (lf 7969930273233320935450) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1204363) (lf 8523800663) (lf 8191327249606954909756) (lf 1204363)) (node (lf 122606218076303) (lf 963864887317676076) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823350956079) (lf 9298185932829023305780) (lf 69823350956079) (lf 69823350956079)) (node (lf 1794139) (lf 1022439173552586808) (lf 1794139) (lf 1794139))) (node (node (lf 7453250302387237781643) (lf 8389599297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 1144026464598868044) (lf 7046766631) (lf 7046766631)) (node (lf 15369609413) (lf 9371927886321861476428) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915530088654) (lf 7969732107153134878732) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10182836929063844724740) (lf 3522861) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953428137) (lf 7896071241543333707806) (lf 12953428137) (lf 12953428137)) (node (lf 51132727140365) (lf 1022439170599796748) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282196222757367775272) (lf 7010591491709087449108) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 8043618172539877081226) (lf 3408225) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 9372062976718496792620) (lf 12416622745) (lf 12416622745)) (node (lf 1794259) (lf 1022424877887946778) (lf 1794259) (lf 1794259)) (node (lf 1958095) (lf 6936804522011184791584) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1105927) (lf 66527500640313) (lf 8117540284307098763344) (lf 1105927)) (node (lf 10625612834976808763408) (lf 837768495663366196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819325103) (lf 9371864826031473524794) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1130531062436134972) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 43433863667727) (lf 3326217) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959791659) (lf 1144031962022789206) (lf 3959791659) (lf 3959791659)) (node (lf 127008023109831) (lf 9298276019115222040654) (lf 127008023109831) (lf 127008023109831)) (node (lf 761945) (lf 5903633721598635327502) (lf 761945) (lf 761945))) (node (node (lf 10256777031044682629126) (lf 3391803) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466515) (lf 8412679154799943008286) (lf 1466515) (lf 1466515)) (node (lf 8117504253868195217548) (lf 1022424877082640398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 7305631311597431685142) (lf 892971) (lf 892971))) (node (node (lf 14832607393) (lf 3441003) (lf 14832607393) (lf 14832607393)) (node (lf 34638710399003) (lf 8043645202929371578414) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832836757) (lf 1022424878290599968) (lf 14832836757) (lf 14832836757)) (node (lf 974965) (lf 8117423164328507850784) (lf 974965) (lf 974965)))) (node (node (node (lf 79791760605869320014184452) (lf 2072827) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 29140078370853) (lf 927843786880041018) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592289) (lf 8412634137495366893632) (lf 4362592289) (lf 4362592289)) (node (lf 16980353229) (lf 1044959921273897028) (lf 16980353229) (lf 16980353229))) (node (node (lf 1187857) (lf 3162391) (lf 1187857) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 1144039658738401380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 9371972930014716657754) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 6789122473134578204686) (lf 1876069) (lf 1876069))) (node (node (lf 5972893717) (lf 3293509) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 6862972516317008347180) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858300559) (lf 1022421578950361108) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 8191327228716233981974) (lf 1958059) (lf 1958059))) (node (node (lf 18144022421519) (lf 3416479) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 9372062977818008420398) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106488855) (lf 1022420480512458788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7231871364596804927524) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 548875) (lf 2040053) (lf 8191210153817619808312) (lf 548875)) (node (lf 105014166282395) (lf 1116979578067157022) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559221) (lf 8412643138097551884340) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061472918) (lf 1022438072832983078) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 2885787659) (lf 1148555360443678942) (lf 2885787659) (lf 2885787659)) (node (lf 10847144904496058220550) (lf 1116998269764829248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 9371972915721065496640) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 1130531064717836382) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812127763) (lf 3260709) (lf 1812127763) (lf 1812127763)) (node (lf 11745419407) (lf 9371729702649489375262) (lf 11745419407) (lf 11745419407)) (node (lf 14698537163) (lf 1022405085738827788) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288199) (lf 8117459183229922230286) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10671579283) (lf 3490135) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974287270038) (lf 9371810775139363586092) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5436465229) (lf 1022435872735952918) (lf 5436465229) (lf 5436465229)) (node (lf 15906676909) (lf 6789140497428692369440) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 16712130775) (lf 7674737351848366751806) (lf 1597587)) (node (lf 122608365592727) (lf 1144008872278605868) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705567) (lf 9372062981116543303732) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608357357961242) (lf 1022424880169648188) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 9887797105876965343236) (lf 3195139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11342766245) (lf 1035941173053407310) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 9372081008709192351820) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915261587614) (lf 8191201122429109239820) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10268876947) (lf 3457327) (lf 10268876947) (lf 10268876947)) (node (lf 1417361) (lf 9150449838557864919070) (lf 1417361) (lf 1417361)) (node (lf 114912724082885) (lf 1022399588314824718) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 5903651740395191353366) (lf 15638257865) (lf 15638257865))) (node (node (lf 14832378011) (lf 3457381) (lf 14832378011) (lf 14832378011)) (node (lf 16711688377) (lf 9150395804158429397038) (lf 16711688377) (lf 16711688377)) (node (lf 14430134467) (lf 1022439171539320858) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 8191183119025716002848) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 106113677910169) (lf 918833289090400308) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551866543) (lf 9298140900131284402234) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369947) (lf 1130517868430622782) (lf 8389369947) (lf 8389369947))) (node (node (lf 81605370723245044590043142) (lf 3260685) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 9371927891819419615318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 761889) (lf 7305586271203111387150) (lf 761889) (lf 761889))) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834789) (lf 9150566932148176764958) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707854109071898083468) (lf 990869989991612430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 8191075027137100775446) (lf 811051) (lf 811051))) (node (node (lf 14832607373) (lf 3285391) (lf 14832607373) (lf 14832607373)) (node (lf 94905178115550791936065562) (lf 9298077843139431333934) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832672917) (lf 1022431475360464928) (lf 14832672917) (lf 14832672917)) (node (lf 974947) (lf 7969885240535582031904) (lf 974947) (lf 974947)))) (node (node (node (lf 1384583) (lf 2072701) (lf 1384583) (lf 1384583)) (node (lf 88255274378863047984037892) (lf 1135009369739460666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362543137) (lf 8412643144694621651008) (lf 4362543137) (lf 4362543137)) (node (lf 8523604059) (lf 1130522267014070342) (lf 8523604059) (lf 8523604059))) (node (node (lf 2214731789) (lf 3293463) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1144040758115811430) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 9372063002007264231514) (lf 15638012103) (lf 15638012103)) (node (lf 64328208785445) (lf 7305631307199385174030) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10268893333) (lf 3260743) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131406606508239) (lf 1130517865612050452) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056363) (lf 7010483408616565243930) (lf 2056363) (lf 2056363))) (node (node (lf 52229017165839) (lf 3539325) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 7600896326860307644468) (lf 68723570860085) (lf 68723570860085)) (node (lf 103367511432038939215151126) (lf 1130511269615927332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 7231970443788607258660) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 1138821) (lf 16980549813) (lf 8117423179721670639676) (lf 1138821)) (node (lf 122606352326807) (lf 1144001175831429150) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091061) (lf 9150548929844295155764) (lf 16980091061) (lf 16980091061)) (node (lf 12691900403601495359512) (lf 1130506872911527992) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 10403029131) (lf 9408965512754617893054) (lf 10403029131) (lf 10403029131)) (node (lf 15503532199) (lf 1144019867529101376) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 8191029985643268849676) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12013723795) (lf 3227943) (lf 12013723795) (lf 12013723795)) (node (lf 105015105904783) (lf 9150395795362336374814) (lf 105015105904783) (lf 105015105904783)) (node (lf 8043708269824413548682) (lf 1022418279878557708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 7010438369321756573716) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12550627475) (lf 3440987) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 8486430109994477797420) (lf 1515577) (lf 1515577)) (node (lf 14027448521) (lf 1044959918186889238) (lf 14027448521) (lf 14027448521)) (node (lf 8523735143) (lf 7305649331493499338784) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 106501) (lf 2089207) (lf 8191327250706466537534) (lf 106501)) (node (lf 8191210140627843104918) (lf 864786794892754990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405487) (lf 7896071256936496496698) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350227) (lf 1022431477239513148) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 1384613) (lf 1144027563976278094) (lf 1384613) (lf 1384613)) (node (lf 113812943986883) (lf 9298122896727891165262) (lf 113812943986883) (lf 113812943986883)) (node (lf 6376103969) (lf 8191291194421656813580) (lf 6376103969) (lf 6376103969))) (node (node (lf 12147957909) (lf 3424565) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130491476929937422) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241449) (lf 7305604289999667413014) (lf 15638241449) (lf 15638241449))) (node (node (lf 12684845197) (lf 3424615) (lf 12684845197) (lf 12684845197)) (node (lf 106115288703129) (lf 7600896323561772761134) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832836819) (lf 1130493677161185312) (lf 14832836819) (lf 14832836819)) (node (lf 16040927441) (lf 7674692299359418548256) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1630343) (lf 9187586568371679461560) (lf 1630343) (lf 1630343)) (node (lf 1335331) (lf 1026919680147488820) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 9298194943326812946490) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1130525565012131902) (lf 14832853197) (lf 14832853197))) (node (node (lf 96217938911371) (lf 3244303) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 9371972927815693402198) (lf 5436416071) (lf 5436416071)) (node (lf 663585) (lf 6936669404126758780942) (lf 663585) (lf 663585))) (node (node (lf 7895918115861830975622) (lf 3375425) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 9150611968144450551838) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523106831) (lf 1022399588717477908) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 8117414151631694954518) (lf 1958125) (lf 1958125))) (node (node (lf 990895282853200012) (lf 3473779) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911276715) (lf 9150548926545760272430) (lf 105015911276715) (lf 105015911276715)) (node (lf 990910679371776148) (lf 990879885596262432) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 811059) (lf 8117504229121800667168) (lf 811059) (lf 811059)))) (node (node (node (lf 1384581) (lf 1139548161054703836) (lf 1384581) (lf 1384581)) (node (lf 125906229436579) (lf 918839886160166976) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421857) (lf 8043744292016778559552) (lf 106115691421857) (lf 106115691421857)) (node (lf 6376054815) (lf 1022435876628267088) (lf 6376054815) (lf 6376054815))) (node (node (lf 10805715087) (lf 3244315) (lf 10805715087) (lf 10805715087)) (node (lf 12684992653) (lf 1144050653720461432) (lf 12684992653) (lf 12684992653)) (node (lf 14564335817) (lf 9371981942711529554020) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644005) (lf 7231862345302922264590) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805780629) (lf 3457357) (lf 10805780629) (lf 10805780629)) (node (lf 12416606359) (lf 9371756731943835041836) (lf 12416606359) (lf 12416606359)) (node (lf 113813078204559) (lf 1022401787874983958) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 8117288053041151606810) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915351) (lf 3441023) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311917) (lf 9371783757939645825076) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 7969849213937586257956) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 7969930291925018607676) (lf 1138823)) (node (lf 87421577519247) (lf 837764097751072812) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356244527) (lf 9298140896832749518900) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043033) (lf 1022431476971077688) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 11476787339) (lf 1040505) (lf 11476787339) (lf 11476787339)) (node (lf 8486285992611741450374) (lf 1117004866834595916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495683) (lf 9298122895628379537484) (lf 13490495683) (lf 13490495683)) (node (lf 140202699579599) (lf 7969714092754625363980) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433773) (lf 9297996769550045495326) (lf 1433773) (lf 1433773)) (node (lf 42336231399437) (lf 1022425976460066828) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7010483405318030360596) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14698373275) (lf 3244381) (lf 14698373275) (lf 14698373275)) (node (lf 11511308769138242289688) (lf 9298185928430976794668) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 941365585509941392) (lf 1022408385213284378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735087) (lf 7010510433512864399392) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1155205) (lf 2039929) (lf 8191345268403510935620) (lf 1155205)) (node (lf 35736342749201) (lf 1135002772535476270) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953575583) (lf 9150449853951027707962) (lf 12953575583) (lf 12953575583)) (node (lf 120410684874907) (lf 1022438074309378108) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1171471) (lf 3211529) (lf 1171471) (lf 1171471)) (node (lf 1908905) (lf 1035945571099918422) (lf 1908905) (lf 1908905)) (node (lf 127008023060679) (lf 9150611994532729618510) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 5903624714399380570126) (lf 778321) (lf 778321))) (node (node (lf 47830836387863) (lf 3227961) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 8486430102297896402974) (lf 12148170915) (lf 12148170915)) (node (lf 130306155323533) (lf 1022420479036063758) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016041) (lf 6789122477532624715798) (lf 16712016041) (lf 16712016041))) (node (node (lf 12684894357) (lf 3309929) (lf 12684894357) (lf 12684894357)) (node (lf 136902151184553) (lf 9150422825756193669166) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832787605) (lf 1022420480244023328) (lf 14832787605) (lf 14832787605)) (node (lf 1941737) (lf 7231979448788838760480) (lf 1941737) (lf 1941737)))) (node (node (node (lf 598033) (lf 1024123) (lf 598033) (lf 598033)) (node (lf 12013838499) (lf 1144013270325116980) (lf 12013838499) (lf 12013838499)) (node (lf 35738356260921) (lf 9372080998813587701818) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353243) (lf 1022435875822960708) (lf 16980353243) (lf 16980353243))) (node (node (lf 7600770206283894702214) (lf 3227925) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1417261) (lf 1117018060974129252) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 9372062999808240975958) (lf 5973286981) (lf 5973286981)) (node (lf 1876195) (lf 7969687072256372719630) (lf 1876195) (lf 1876195))) (node (node (lf 3825410071) (lf 3178821) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 9298275992726942973982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 1022408384810631188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 8191210135125922136086) (lf 1941675) (lf 1941675))) (node (node (lf 18144022454295) (lf 3449251) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150619963546) (lf 9298185929530488422446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1098999269854576788) (lf 1130525562998865952) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056437) (lf 8560262115688654241824) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1646737) (lf 9335178535360133824700) (lf 1646737) (lf 1646737)) (node (lf 8412490009117514285188) (lf 981890280809250880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 9371909865326282195008) (lf 12953559225) (lf 12953559225)) (node (lf 52232909938767) (lf 1130525566220091472) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187981) (lf 3490079) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 6641602572536254922782) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 9298276032309361573990) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229092) (lf 7674692289463813898254) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14563942553) (lf 3457359) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 9150422824656682041388) (lf 12416508055) (lf 12416508055)) (node (lf 8781650092566125297862) (lf 1022408384944848918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 8191201130125690634266) (lf 8389500973) (lf 8389500973))) (node (node (lf 34636696838159) (lf 3309953) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557187757) (lf 8043645206227906461748) (lf 106115557187757) (lf 106115557187757)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599349) (lf 8117540260117842952228) (lf 8389599349) (lf 8389599349)))))))
set_option maxRecDepth 524288 in
private def p35015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fe07d808688e721b462a886b19ca33545ac818710d233f48968da508e621a467e886d18aa44b44358ce519aa2d640c38da50d1221743f987e70fbe214c6d0872d19ea1e5c412888913f611d44d48c8d08b623fc237830d072204f41034cd5a26e11d48ad49b9904a1e5c5718ae1137233042c985991952021c337864d0a02187c4448cd513ea455687a914e937320943cb86dd0d0a22244fc89d11372451430d8cd488e711cc8aa515b991a456643488a319f9455e4fc8883228944de4348cfd226e45564518c8ca2970604043513790d233f44368c55225a093423f8dc50fce1f7c42987c30dae393a896c423085a32341918bdea2231fbc3f388110e66214c1b186fea2030ccc19880869337219c4cd50f9879a309431a45df872a0e3408a817302ad175e2eb87e30bbd438e8a386470ee616d42d982d1059a00ca834c193081641a286cc8690f664402612c94f12ba26724bac86b12e9307643388150cca21da60bc10304a92fce89688909317277c4c547758eea2fcc87c8c2f0ebe1d6c3ab8785185a22a4601843b11221fb48714c0b935226025d7c181057a2dce08380868eeb1dd43c28c2c962f25744a747758eea1e245b9488393a226e23bac86507e2220c4f989e50eea1e1c3c18c0b184a2014329887493871d5486c894a910724a44418c1d2222270c58b869d2295270e163875b0eae20dc448888f083a115434c8baf182622163d080c70609220e4a282c707e21d6c3ab8883162e41848aa841d185e20dc4484883932621944418c2f22961a8c3528c171826193c281914e91070b1c432888313861dd444287870f06302c6128501226d220e4e18993128a0b1c1f888650eea0f243ec87d70f0e302c28086510eaa220c3165155885e41828a9c4c70e29454684689e4a2971d6c3ab845720a118ce4328421030e452c1e587530c65453e2d1866b0c59453643281870ce218c28a5c42120c1452607c80dea28f1da43fa8646a28b12bc3855143894200ca8a0c2bd078544fe4368343086a0f8a89ec5930b0544ee27a8086a27321b421a834307b944de36d8754a1e714242d386570c8d416e436905907c2416c1a4834b21e523ce4f088f292132424461c8c300cd4166436877105b20b6c82c5135920e24fe4ee893ea26710048875131938a279c4bd49919322250e4d18942917722ec48f512f8f0e1f12896c7ed07b544ae4e48754a2531e9444751278f1244962879108a1e321b43fc8349069643c4324512386864392890c2d50ee5447e06d8584a21f064c887511d93e6264a88dc4c720a944663c291178f4e1f1288ac8152227199443d48958f4a2252888c89b185d435e436834321ad443e436834308920f72886c5a90b5600ca885c2bf0669183e41e81550729182630787eb0c1144263d38772a20f14442868032a20b1b843d684c710721c62874c50521d1440e41a888ea203113c44850ff88aa224287dc2b5055e1bfa87cc89b185a1e1487d90f8a1fb1b84372829ea1f721b4201899aa1f3228c60150f79176270c3aa499b902a21e245bc8b7133543d64f38994a1e71454878c513006543be2858507006522d645a8994a1bf437c4fb50ed8dc61b9401950eb8b5a1a5c324497793a225da874c7952159439e05f8582a1cb20f40aa838ea1c710041ed50e18ff2184245cc8b91265437e4ef89b6a1bb0b241815063a0c61d524c6c9b913a22632866c889219a0c0a86dc755133243664e889c8a1af11241ed50d58b5a20f434b81550c2125d640a865910ed14b6316852d132627cc4ba50d392d626ea868c99313e62792867c9d1125d433649789d113f1432e1cf80671282230e4e788c2a1931234265437380860abc12d828086d30da43f28372a18f16b432150c581de091a861c33d07b5430641e8156a17f0cec1c75055907641522fcc7ed0ff2181a2f8c5f10bf21fea85ec04102f2021a389c6e10e261dca85dc25b04fd42e640e836ca16f015c2488505099142d602a82cb059a0a7a859c6df0dc612a2858cfc109b63f2a857c4e909d61512856c86d059e1dca855c0550566021a854c63d0ee5429e1658795214b14243b950a380ae13bc04350a1837a070c1b8490d93c624324b5c9e112d5426e434882b2135427e4a389e711f5427642f87cb0c620f2c4c987cd1176279443a47cb90be25144a688bb116e27944cd862f0c621f2c3a28874a1371ecc2218890a13310ac06382088c671f643195097859e0bf40dc83e0877f0efc1e08086a12b13e40435093a12621d44f288bb128a274c1e4874f0fb5424e3a1874721231f6c1e489d513be2522847c7b50b1141962d6886b20ca192428984caa11b27cc4a2508b849e052411d48b5916a27d2844c58f09fe14b282bd0570c9141ae36d88090ef641aa843c8670f2610644058878a10b1b7c37e5083907a1fea840c86b0a12191a83fc13b03a941f645c895aa0f713cc4285079830e0f4283bc86b0b5a1a4c2878640a0eb21ac2d686930a1e1922839c6df094e1c12838c9f520df279c4a3506d86720f22835c26b0de941a616783dea0cf061c164862f0fb20f42832c50f0b5a1922831c9e7138941864318187079927c64ab89f313e1417e09d836ca0bb22dc4fd505b8c8e1fe41f050598c8e415e2d985b50065415637087af053a1c62829c49109a1414641b8896a09f19cc27f84af0ab9) (ReplayFast.packedGroup 6 0x37a60298055072932de4048c4f93be27564ea87da91a727844694a6993ba241a4dcc62b0782295c3f387df14d221541d989b8959b20943cb860d159a182a61dc8250f2e16142c18acd8cd212ac44490df0e1526e639f872d0fce1f7c42a8cb70f861c6c36d886b10ba1fc43b6876318760c944dc808721461074188805315da18342c18797104a2b346278ac498771f9c3ef8855075e1cfc39687e70fbe215465b83a90f861c6c36d885d0fe21f9c3b6876310da30ec04390a300a601445378aed14822a4c52e860d0b061e5c412842705920f9c19c8ac5156a0f248a28883129530ee373886d065e106c1428c3b18822e045fa826b07e637a261dc86d0836228c5c68c0507da30ea65bc6e710d221b462f8afd0766021c880832f19362ea41f483a908360a146188c3b84d637a2534c62b0f861cb439f871b07821b6c52b886b10d21db43b1861314d233c457e8d0316fa30ec334861b0c46338435380870b4603e4192858317d212ac3cd898d905217b44c6870a987721a44358cf10eda1d8c61d866d0cd6332c670857f0b0a187c07c90a2989f22248ab8ab49197278c4654acd8cd22b343408685158a32dc04380f90b092b363348ad5199a021c34580f90b0a32ea534c62b0f861cfc52b886b0eda1d8c4368acd189e2b5453486690cf219d465d8ccd0b0a187c716c0f9010d2b36315884f14ae1fcc3f3886d0cde28645348acd2202380a566c62b10da19bc3f387f30f86213c50c8a6914ae1cfc5be8c3b10d621a430f81750d562b34701c8a318812b36566843f14752b363f987e7083a0e3a534c62b0f86295c39f8b7d109e1fcc3f38a691476108c2168acd010e44041928bca94d3295c31587c30e7e2df461d8a69050e1cb4435886910ba1db43b1841d061a0a7c0188e030c3e17dc043910101f2160c4518c731796324c3ce82c9104a4332701c6a70d561334118858294d31cfc5be884f0f8621ac43487f30fce29a451d861b0d5632ce1178390987739fc36b8dde96fb05fc535c103010d29a63f987e7083a0e3251dce4f0dae371250cc05300aa0e42315c3c114ae21a43f787e70ec621b43ef87c510a62df415e81070c56286404390ab00ae2bf4537871715da228c54983b908fe0cb452e8a3b07da28b250cc7df0fce214c4348afb143229264518a90943321b453683b908fe0cb452d8a1907da28aa315c7df0fce214c434862b075e28a64548a1f91362a5250cc043008a391c6f486eb1c61253e1f883ef143118ae4028777020e1f7c3f3885316fa1b6c45483af0ec61fbc3f390ab0e2e0af4043805710da29945448473063e288c1f89111147511ce4348a97104a1e5c4358a8110da299442e8a39085a0b241d48a4d07de0ce41e4894b1292253c4e889df12ba27244ea89fd0eaa1f6c31588888783295c3f787e70ec621b43ef8473078228a439987c50dfa214c37f82bd020e011404390ab0046015c38b8a6b14d2287c5328a8914760fc41f78a2304f6293250fc7630fde1f9c38b805710d221b450f8a3b113a2bc250fc3f707ea0fac50f827b149129a63b187ef0fce1c5c02b886d15da29bc5498a69147529ae15e83b9065a09f2534c3e907ce28b413d8a5c9477391c70187091c6928a652b8a29057a28ea52bc7e70ec61f7c39e87c514ab13dc4284a3b94520f042398cb322b621a44368a5522ba45841998a3b08f226542168e2c94ab2954199832f18760fc45c44a5594aa2a0c542808694ab0ee452b83bf14d20fbc52a4a5794d60fbc52b4e17820a021a659d15908ba4572514c3c108e621a43f387df10a61cfc39e8a291c2e32cc23791671b8132ce1e087df0fce214c39f873d1966456e570915e945311cc1e087df0fce214c39f873d22d2456c51483ed07de2e7c1968c8ca2d321a4236846b1b7a459e0818995113a2b845718086a2b721b48b08c3a94531fcc3ef915b06da0104514915f95c644046464a2980820fc45148a851b422e22514c041065a28a4880515b94ae29548808c0087832df439983c09acb0fd41f58bf096fb1f9c3ef88510302214a1e0c47310d2457c6b28b7d078244b25bec8690fce1f7c42a817f02f62df4196912c96fb21a43f987df06da459c436915b07de0fe45be5167913630a28adcdc10dae38e26b2c47300ea020443487f30fce21b43ef8cfd18aa456c42a817b06da228c6138c8d065a2e7c14283ed1bd2385c1ac8d64a2b70f048ad515f8fce1f7c8af818122cb1f0c429515f8fce1f7c89bc7c310a133563118854996721a466a833322b9251e3f9876d0ec621b43ef806b066603e41978583083613341b7803104fd11ce3ef87e7226e214c39e8855128e11cc8af889b1965458e1b790bb072132ce4348ae715ca1fcc3f3847522022b360ba838e95972b345658086947b1a043428cb294770c8c51e8a3b220145865358a692201457e4a3847322bb21a48965137928e11cc43483af225b226c4548c8ea2230ea420d4987918227744c34da1865e021a66ac89b132926e63b787632156021c028831a932b2b945738086928f1fbc3f3886d0fbe1ccc88888530dfe11fc178841a88e70f94435886910ba1f9c3b6886d0fbe33f46728c55225a33545ac8689030e11cc0db81bb1b42214c42a871b0e7e1cf43968cf50f2e20944dc88890a9627d465489e70a0226544a386350fb20f2a6d0c47f22b5)) (q (ReplayFast.packedGroup 6 0x138c6ea49298b42296c54889291c73112471c82c914d938e6224845714da2bec43283e706722094848485d817e2a4403b8069135e1cb400d829f147e1f743f288111096296c71e838d072238b471c87a710b938e65758069003a011403c8ab30996031c508815508ae08bc5618afb0d1612bc81d485d90ba24a61218a1090bb01a400e807902aa08bc2668586895b048c51f8a911c2626bc3968045077e2b844078df514b609a41358e2d095a3efc71e89c710b912b6515880f0db61c6c5758a3f1bea296c404879b125212b26fac04100860cec6fa44ad95d628140398041007e00d400b8069003a011403c8aa10a92141455984cb01c23c347618e93095a058c0778dcc92531de437889ab13e624a471c4e3d8082011479083591f5538e66e083049c5b1f0c4d74e13884e35044158afa9beb0ea41b74def84d6379a6edc2a31c2537568ad80669ba30c2c18883e29b9b019c8ad80b09b8300fc02182c30592363417e4dbd86b20d6c2384db7914643fc57d4d8d881629b26bdc7a905aa111c18d4d6f875e10d41c64d5b859e102c17e4a6b94d600fc0218e9101de3b92535c03f008629aa6a0c41d084e2bec689c7a5112129ae07580e91d3526be40789ae94af1e8c38b4a498d4644a24d7c123135e2bec41587a510a6224423c8a9108ae284412189c7883a0e5c2258455075229b451f8a5b10ca0b2419c83e708e20f2484689569373169c32d85dc935f29244c6c3af1062214a1dfc6df077d251e43082c3059e29b42168889067227d483783c88c5726dc4ef897c877f203439986fc8247048c1df862b10d221764518afa8c5722a41dfc62b0f860efa239c61b0c0d0f064e889ae877f048c020803f00860114315872d0e360f04435886910ba1fcc3f8876d0ec621b43ef8549077e11cc19685db109e0dbc4a3889b1549251e01f8043008a21a438588dd04d637d46f785251a25237644d8a2e8e17226c52f447390d2287a1dfc6db15a62bec5368aeb15222a844128797065a0c8c3bc8501145628fc163842d0eaa271c4e489c513be27444f389b713f224ac3858889060a12ac34280bf0b062aca091c62b0e7e0f0452b87e70fbe20fc4dc916108e638b446e894708ba0cb41999101077e056442a8dbd02ea05ec6bd8d5b1ade00e408581231b6d251e8b087df0fce295c315873f078226e42398e2d11ba3744535872d0dce26344548d8d10aa3504043832f1ba221a443686cb11361afc6ed8c7518862e3c6ef83f10d4237040e689469a831fcc3f387df00f605d40bd8dcd063e458c6a04dcd9ab636f43f987df066a37341b682f106dd3736434886d1136310c60383ef06b237041788db69b1b213c71c4d4190da2dbc20d8dc0931b2374535862b0e7e45841e089b908e622a43ef87e714ae38b46e8886b10d21db43b1889b0d7e1b4463a8ddf1baa1aac6e685f721cd237653583c10c5626e48b084730ec61cfc36d8a5710d621a43b688dd1a82363423786d7131a077444d86c318ea39fc355861f0bee021c07c8582931b11bc434898d11362cca4c6c46f109e184c396871b10d621a442e876d0ec6226c36786c3192a321c63a8e7f0d4231fc41485a31c7a160c255898d0bda1d248aa89889c7b1fcc3f38231045a0e3a385c7970e1535068b086d71a8123064ee88c100cd261e4c380669b1b213c6c64e21961610b458d48dd878218ac4dc916108e61cfc52b87e70fbe20fc22e832d066644041df815910aa05d40bd8d6f11ba363636b8e209adf1b9c3f987df050a103c1b648dd8dae36346b78df5021600e4091c35905520e8449e89e311ba048a6c1c9ad13be27a269bc173010d29ae2a887df0fce295c315873f22c20f044dc84731c5a1cb453584cf1a6e37446c185f70d8639fa6c1c7df0fce38b46c14e35861a0a7a6a0c6d51cf134de52b862b0e7e26e48b083c108e629ac2a8872d099e1b5c69b8d409c5b2df450c88549a6f1fc43f387df0cd215646e688550c1628640b98d369b9b2df430f8d379c5a34da6a0c7e70fbe350442a8b7d0bee377a6a0c84f143238e2535c3c10c5626e48b084730e7e295c3f387df14d6350442a8a191b9a38d471cc6d11ba9239e4f088e69c6b1f9c3ef88550dae373650c8d839cf21b546e84d418e7e186c2a8886b10d2350435390df1cfd35065be855110d621a42aa86d70d4e377a535c3c10c5626e48b084730e7e295c7358a6b16fa1b5c6e64a6ba2c239ac3688e6e943305f453544738ec620143bb872d0e361b6c434885d0fe21f9c3b687df00a6014402b858308e60f9450c884f08fe18346a091690f32360c4149145136a27cc4d589e50de221d424b864b0ba9360e564889d14f935064348ab9113a29e2239c05500a61fcc3f38391100a1ddc39686db10d221b442783af1a8211cc539889d14c911ce1f583f1151211cc18f8a229a831fc402980570fce18343b680510ec6160c71c8e3d1a8238d46c185570bce2aa25bcc3ef07e2286a5b7d16d16f20fbc5b7516d87e20fe45f54a6994d223aa8b5c9e311b945a6578889d1511459e1d98086a2c31f0c315515f96ee45761f78b82a2b7232c45f515991362bc250cc7f30fce28628abc10b0285437e43490df222319ac336866f1971437e4358869219b393c66786731979393e33a86791961391e26685889c6338c42168423179538c65f4841f1935) (q (ReplayFast.packedGroup 6 0x48c1fa851b20020a24384885110a640741ba84cd0be61fea28dc41d00e6010401f8019002e01e4175851b22521e9422b87c50ee615942cf85310a12069c0e9451b87ea1ddc36d885f007e011428d87650f4e1eec2a4889d06a62adc31fc4ff1549146e1fa87770db6217c3b984fd113a0d4e5388a4305920ce41e4879b13850a263f18707007e01a400e8043008a01e417e8fb520021d9c23787090f8a401c80e884d06f6133426585690c1509a61448323147e0a2413487e106a637d452d86ef12650a261348045077e2b840918289063e28ac54887e90ec21dac3fb87e1008643fc6fa8afb14b609ac1f98de70836111c6f583e30852064c5084289952209a43f489af0e5a2bac38d8045077e2b840918a3f1a8226dc52d8289145609ac4944289947e1e6c3b4876b0e3600fc021804505fa1f0c1f28549154236343bc88090db621941648339079225144a589f313a226ac4e486f10eaa147c28d8d2084d309a41918045077e2b84134831f0f5226bc3968aeb024618fc144826984d21bb41a9c9c5075e20c451f807700d226bc396801b053e0d4c38d8045077e2b8436d880908fa0e3419b834314da2194164832d14561dec1f686f3135627cc4a283c9085609345084353808a0efc5708831075e11f41c6833b06a6296a376c2690dda01141df8ae1135e1c6c51f8a910db6048c70989b714b624a451588090ea229b443282c906720f9c1e4894513e626ac3798779154201144d7803f00861f0c2a4854f0ee2071c17e46ed936e01141df8ae114b609ac5158751024628fc5488e1314da21941648a5b07ce0ce41e4894b13a227244a289f312ae01141df8ae104d628ac40489af0e5a2bac3cd807700d2006c14f8269047a1c6c36d803f0f721f0c2388397101e39bc376885c8ea300fc0218d5a84d309a419187508ffb010402189588ea32a4413487a9024620c46db463f90622a44515877b0e361b6c3fe8df514b620241f986f3135626b44f989df1326248c17182c30ea21d4c163877314da0d0c86c844707c61fec57d81830c7e064c2d08ad314221a2431a47fd90621dec38d86db0fca1ff4408884b0de6296c4d589ad07e627cc4ef89b512460b8c3a582c714da43642238afb071a2094143870c85130c7c5158045077e2b8413589c484d301040218a3f04d20a244998a5b12b30ee42078368926701141df8ae1135e1c6c1d788090db60cb4515877b058a1bcc4d689df12460b8c1f283ed090e10d4536428985122712494c8090db61dec16283f30de6180e17184ad935a277c4914289808a0efc5708809024628fc5488e1304d201dc03489af0e5a006c14f8aeb0db601cc01f87c3066a0b7c40784ad051239ac30142899522010c0228f951fce11bc14489291fd512b64188809147e1e6c36d8a05008200fc01a80431266256442789c713aa12b47f28f251f263a947fb8ff50512058c07784df0a4a37324eac073002e01a40218a1101ba090c77249c7947e01cc00b8069008601147f98ef7095a0372134c2690dde271652d89b7902237d2377c045077e2b841a9c26b065a28aa134c353008a0efc57082690dde1bb44078df514b609ac51586039522203c7168df514b6048c51f8e13135e1cb4575879b00ee01a400d829f008a0efc57086db007e1ee43018959066e0d0c536886505920f9c1e4894b13a2272442ec75509fa15243b98aa105d6147c28d8eac8c0737d452d883115222bac38d86db00820114427885d0c06251e3fc85da8c07224457d80bf00ee01a400d829f147e01d400c87fb072a251c5088157018e180430185871565251e575882510c228fc3cd807700d2006c14f860f158626dc1678a6d0cea0f9c4a349b7807e010c3b982fd09fa0f948348a6d05920ce44e183c890bb0e5c6fa8a5b106202fc5488a3f0f361b6c01f8043095a284406382431566271c57d845b10c2209461d82cf0a1e0bf456983e50d1211c44f8888886a738b402283bf15c209a44078df514b609ac51586ef0dda048c51f8a911c2626bc3968aeb0f3601dc034801b053e1b6c3dc893312b2213c42e835312b73f0c3688fc486a720c451f879b1bea296c49987fb0b4201cc020801700d212b44e380dd15f63afc69a88251b7a0d4c4ad87db12ba276a4accdf514b620c442a8e3d071924ce19b834314da219416483e707920c14496d0cf129521766fa8a5b106228fc575871b0db601a400e8079109e090c50884ad11222bec430892d0ff20ddc1a18acd14da2b0c26682c910b924b64488afb00ee01a400d829f147e2bac00e80790c1e2b0c2668dc110bb2094430879b060a24b4495893313be279c4ae89b7138a27f48a2875511122acc27e86690afd12b61ba8e390b421fea134c123147e2a44709807700d226bc396801b053e2bac02283bf15c212b442e8e2d147e01cc03b83351bea09a44048a5a84d30b7c548871b0db6010402288311bea296c1348e6f12523c846e48fbf138e36f41a9837515f625643fd882513be16844ea4e6f9bea296c4188041008a21547378f2d06b24032737ca5b15221b6c01f80451c7a0cdc1a18a6d10ca0b241f383c9128a27cc4d586f11cd71de455086630a9d38f603a801900d21fec1c885a10bea38e40ab49299bea20c4502884f1c7a0dd449487fa9c7b03ac020803f006a01148158f2d1d6240b40b1808b015a) (ReplayFast.packedGroup 6 0x3a6e02b90c89d2721ac8754e9190d6431a73cc86d218539be15790ba853f015414f44cd80ae1332268c05709a1132e02b84ca8993015c26444cf80ae133a735c05720a5224e4348892912321a4448488f90d2223a44bc869112d391e434905084ff010c13f464590d61912321c86b0c850f8e43683e28c9321ac324464190d61902323c86b0c8d21ee433887a892b1b8c24a40e180a20382072c05101c91c66370871882af014c0ab40e380a2038a06ec05101b9037e02880de817b00fc05e46ff8dbe1bfa381c6df0e051c5e37087168e2b1b8438a427d808609f2142c04305090a0602182808507010c14144a9808a12a21edc86d07b50f7643683dc87bf21b41ef43e190da0f82380c6df0e011c1636f870490ff219c43f487d90ce21f243cc86710f121de433887699ab014466a4a4790be291a71ec86b21e51c2e021870a877f1e0c1df4e3990d6451a716c05521f9384e02290b29beb0fc46e44dcda2621d526e4c1870f9641826e0c0dd013e36f605087728927133437184930ff536de3fd811f1a8136363b582db05b21fec2d7c5af0b6200ca6adcd5b1f6e1b447dc4d5b8dae1b5480f4d418ed61da405390ec996732cc1c64d3583b6075404b80bc8e1b1e5c386498190c21e742af888920ba260266ac0fb0ace2b32575c5630922132a569c7e10fd22142566c0a101bd1bd6370829d0de92ace406873310a12a863bd8a8784d60b8a535c3430892183a531c67d0cde2d42523c86310c233c251ac82f0f4e1b843969152943f13fc2c7855e943b203c66a4a11904a209c66c494f8766253a37ec80d20f61bf2502c82f0c161f8c42a4a01905e203c4f8c61b10a9275601585111c8d27262d285da90b719e43378cba90b321643ee885a938f144406c80a6938b13b42798494932705d40b9885492b31e9c282858492af203c2d387fa929f0ec40434945992612bc63e492390621cfc1d8885291bb3e6c79183591f5d1c2e037802305010d4e7768f4503e63dc2134cf771e9a07cc7794069901e188442840358f4e1cf42cb87c4803700d419180350082010c4ac812304d201a449c870b024601a449c8269008a0efc00d889b15c9006e0918269006a006c03488dd1272251413582690efe00d41a982c505c61b6c403892313be26b4379871b12ad251644d8a4291bb24e446e406984d200d400d806906a70cb44a78a4707f22872034c01b00d20d4c220870a86a701141df841d1062110444d8352917722ec4a2435395ca09ac1a9406980d2220446ec32d11b917d63f185f510a901a6220832d145d006e03480770036264a4dac6db135624d4379835d0e360e5c42949af8dc21bd24c9c831068635bc14f897f8e5a255e407898c927320ac689463f87ee0fac50e4035806a09a4091863f143e1ea441590fe924b19446fc47b992721bb64e88924806b09a43dc86ed006a09a402283bf024618fc40387e910be2a0c51b8a630eee0fbc4ab887513ca27cc4a28751083a10b46898a9492af1fd43f08041008a192c2ee46ed8c7e048c01a87e905121bb454a492f8082010c6b18de706b2385201ac269006a1ee64db88a914951d46164906c8deb1cb44168a56806b00d4376c89b04d100d6091803510621bb431f8a948ddb01d403991291a26087412a451b85d61dca01ac269008a0efc01a88a9150500d60398077006a0cd2144c44b1a2500d613482890ea200d4376851b146e10b453146ed8eee1b6c403885f007e011444e8a3714c61e7c1f782c906720f244a2894b13e627444d589e513921bb437a4035824609a41448751106200d46898a95148629c41fa841f06a500d613482890ea21ddc36d880710be01cc01a801700d220fc20e863f140228dc54a8a6308ae0fbc164833901ba0f24535894513e626ac49a86f50de60d741b084e102ca1bbe15690ca86a71ddc36d880710be290c53882c906720f244a289f3135624d4379835d0e360e5c426428984d21ddc36d8831100e217c01f804502460a246898353152a28dc3cf86ef14c60fbc1648339085a0f244a2894b13e627444f289c910ea1d5432584fd0a9a29d4290851d1d610d4e4188d1306a61bbc4ab83f510be22746898045148629c420f87b905d624bc80d49578e5a2274577493393a225fa1a9c8311a261bbc44e83528a37109c2118a3486a70fd43bb86db10be01145218a71083e146c1a982eb125f1bac80846ef86860b3c20583da851309a4144872d0dde22a454346ef85121c6c20e82690eee1b6c403885f007e01143774929808200fc00c801703b6074442ec639034d0d4e3bb86db100e217c01f804514e20d4c52182c906720f2427e894513e626ac4f286f110ea192c28e854d15490a264188269051222a45438a5706f2213640788528f7329c45778a4305920ce41e487a30e2a295c389894b0f8a158c14389d1156e24bc3d083028513107413487770db6201c42f803f008a0a24377c7510c7e298c51b83ef05920ce41e4879b128a252c4f989d1135627944e486f10ddb21d43aa864b0a3a13f42a68a748c7f22a4134451b807e01141a984fd0ee61e9c3dd8ab70a9218fa144c41d04d21ddc36d880710be00fc02286eb0ea20a245318a3707de0b2419c83c90f3625144a589f313a227944e488750eaa192c27e854d0ca629d2144c07700d2006c383829f106209a400e804500f2)))) (q (q (ReplayFast.packedGroup 6 0x3c328f3c25904d9479606580931aed478e179827e96df35d41ad8dfe96db0c4407c833493bf2dbc4ef83eb07ea2db28f0c42b0592426484f83cca3bf100489c508390da0d0c84151c9868647228eec7ad05361c628edd16b11d147663d68772a3af1e7c44451d583e63baa8e9c93706bd24064808982a3a310ec20091cf87ba0f7c3f687671121473646788e0a3970ce41f383caa393111c8e3c2d507c54716415880b10a1467e418919ea31b0d0c223918ca3870a741ca51c1822a055a8dfc425058a22128c6c2d5231a41e2832c3a920c946f6167840b07b546ee41b844b112146e61649060a36f1e4c43c51b586861fea8cfc811233d46ce40e87faa3630d0c21a83daa35f099437951ad8f5a20e42638714a35709ac40486f2a3531d4c1e851a787de1d42832c33b20c90ffe1ff9144a34b205c43c49dd906e1ecc4ee48219042313a8d1c345053d417e1d1833b103a103c82f51a188560b244f1519f875221528cec3af1401466e19d83a906d502c607780b0a333061c1e7519784d60d728cac80f075e21528c9c27b06e139e62038e78a2f3101c8bc5191827642e28c7c5030f4215828c6c1bb07c5462e280914ca313441c3b9518791721d528b4c8931c8e1fb48b4518590721fea881c7ad2205460e40d90848c5b1d34316517b900e1dfc8bd5181812a00ca87fc82d0e3110de21b90fea0d31df4834517f90220ee442a517d90721c5a8bdc3f910e945e619e83dc9e431e847905177903a04ec2ed517585b60f7a87fc2d521fd24264848246a2e7031c3d08a1ea2e3140c06387a10abd45be3e583caa2db141435451698ece0f6a8b1c81d027617628b0c5d90bae2064254515b8ea618d28abc4a10ba9455619e836ca123102c848515384f61e3c382514f8a1243ea8a4c2c706720f3a8a3c3e9058e0f328a2c2cf07b5450e284865d0c8d44c619e87fa930f261c2c8512b813e0392894c2cf1cf1445616c82db2219444e0be8086a207131c2bf50ff87fa39e287ec8330f56223a87dc7950176152a87cc4ab0bd943ce2d385d4a1d7067c82d50e784be09f2871c19f0c8d437e24684c8a1b3195c2d390671fbe129c27d862502f61772868c13b067e450c2ee50cb931e2732864c5a50ba9431e08a8eb0a18712644aa8066a183200437850bb9492160a37ec7390df942ce45b89cca12f027406e5093901e188442a4ffb895e3fea848c2cf07c1422e45f891b051541ee15388c0a0f30b541ed506da0d218c2806c09d01c93f7e3c6900c9f473e8c3848fdea0d3434443a50678b4e195c25385d4a0cb20441b6505d91ce22ca82bc09d1ded414e04e80dea0a320ac447504f8c9a14044d4503b8cae40b62d386409fcf19347f3502b8f66391a80ec33907a140463c68819201b129c84249e18b1e2782803c0fb01c540063c888789fef1ec475f4ff58f223fce33388769fd7168c3288fe78a0218b27f2c2b705090cae281862c864f0cac19380869f571ddc43a4f9585920f427bbc6df210a1c043ef881b056e1dcc174827c9ee320ac7a2c7b1111d25f64be898b0bd93cb607c80e29e430b144d645818eca1602786c48d099926d640489b49877218461d4e3590d6438a6fac86521f114b6431852c9ba321b484b4dc18856419a6b7c85f21252fce1638df4949301446e049d5803e27522efcde90bbd286643590568dfb1b7c37e49ff905245124f9c86917e5279e02b906493c7219483c49e18f32413a386c6dd0e19277e1fb916c8beb1fac2fa495790d6255a144c8690511277643490fe93b721b46e8475190ca1d424ecc04b22ad275e4348a4893a3015471a49cf857a28624e0c3431add26a6431914e92df10fc84543cd90ca0f32378c6db0de109be01d826e84e300ec138426d807609b224cc03d0931126e01e849a815b00dc05640af806e02ba058c0370161051602581448287012c0a141478096051a0a0c04b0281049e01c81268193012406440cd80920332065c0490195034602480d0819f0124067428d809a0a32147c04d051d0a2e026828a825700e4095449d807a1272139c03b04e50a460268290825300e4094412580720492259c04f096512d602784b48963013c258492193ce2482463c9f3118d22c64e788b092cb273c4b24919939e2462487c9cf121d233e4e788ce91b3273c46c4963939e25ba4aec9dd12c5245e4ee891691d7277447548df93ba237a493c95d124d24064ae8900931f26a44c74979935225e24d6c9d1225524de4ef893692d3277c4d6495592aa25a24dfc955138125ce4aa89729347268c4df49539346254a4a8c9a312a1246e4d1891a9223268c48849d3934627fa457c9e3115d25864f1896091eb278c47a491393c2244a3edc9db0fb527364ec87da9397275c3ed48c793a61f6a3aac9cd0ea923164e5875480cf231c03348bf918a019a45ec8bf00cd22ce45e8066802b22cc00a48b191620052457c8af00290f2643283c887a321941e843cb90ca0f2a1e7c865079d21d642f887491132184444463190c618c231ac8630c6918b6431862c8c5f218c31746f38db61bca575c05715d52b360288acc938b1b8c4e2493990d224e2689c8691a253bde028914894af1b8452b49598b262562091c86702453bb64369068912b21a444a4ee590ce444a761c86922513afe43491029d63014c8604ead90ce4452752c6df21f5) (ReplayFast.packedGroup 6 0x1eec3b950f18ff243c294bc77105b20b6c50c529585720a12949c1070f894a464d7928f056249ea947c7a30e5a1f128d2c5db0a821762204c785081246928d9c5a523654a36418838ea0d33fac328906893ff1b744ff528b90163b92944c1ff1dd14a1e0b88156a1e3192428a90f0a36b20c48da528589fe1572378c4970de14a0e396898ca36b21b48da521d859a0b4490e5073903241ca940c29f071949fe15b8334a4fb1a840aa8608a4f7041c19a527986860f6a93bc72b0f461f1293ac9ad139525e6378852b12f226c2939c2bb050949c63f585a910a249be27a84a8a4db061c8e5526b90d220dc91e5269858e0f22933c4a7077d499625084949fbf198c2538fdf0bae177427d92638b4a1892930c17f24bf041412a473b868204c41b647398f1a15142a6908502021cec39c8086a4bb169c32d9162a4b720c41d490bea4b3067c71e5257894e177292ac73f0036021a929c1f324254946180828aa49f03ac23481e1048d49361ac826ca3b3133426490b723b1492e08c81170ff5153e0ba85fd02ad151e08581268a87153c3ae85468a6b150c29a8772a4930d2416c83e0a48f049c1cd894311c5239626a848b024a239424c428d8e120a32003c007015d4916473891302820a2c0ee924385fe037291ac0ef006e012c0859229a45222f2919c17d01ee44ea3dbc7bd0f6e1dca916c84f09f61d04382884f0f061d02902c97311e1161e09085da8b0316042c348d18932255446851fd8b6e1fea870c8e5024942c62d3865b032a190a81dc4ef099d3f2e284903a9f87198c2ec48e592aa23927e0c4db11813efe19d92049f3f20f40aa90e10c1d3a7641d87af053a1c5a2e4c81710fd14fe299853f0ee5163602a816f0526021a1c9c2a90076012c0af88c287170e4c3f6838a85df059c08585e70289098e312880f105a1fea032c05f00c6098c91a8fc500ca041c07c80ff1f863bac74e84d709ba022c7e08fbf0b1a172c2e18f1f1f8e48b429380af119a232446f88d3024a032c084810b03ba055c7a1406580ca3efc27084dd24663f2a032c263008a01947e184d709ca3f047e582bf214501963e190b123fa1464269804504c6015c04382b71f260ac47cf8259057a3ea41778e9d1f9648d47e2806300be01942e58f1f06b21724095871f11b6238448988cf051a02bc17f808901163bac917c56d01c147f6269804504c6015c04382b71f260ac47cf8259057a3ea424692351f8a12a42e586e7245e3c7a2b5c0f523f90bbe91a8fc500c6017c2698dc31b8a3f2c85884e509c23f0c7df81010a76123425488190b963c7c2cf85510ad215ac2b1856d1f920bbc77580bd012e3dbc08681fb23e2049446f88d6a483046c3fd523f82160492916d2351f8a018c2f085f70bfa3f247a1810b245948f619d87faa477097c1405239824e002c056523787020ddc3fd523589ce3f2c27192338f863f0a918c10d0249098e26982631f8a137c7df84d91f8212342718fc309ce3f2c91992310a6e1b1c7e3523384c63f142718fc309b23f0426f8fbf09a63a6c2b486bb1f9148c639584a8a45f0d642e4522d840227644749229a2d60492910c6290be51726031806504e217240954911851e1c3e489890a8b932444471426382ea3d0c30e92291f8613747df84d71f823c342728fcb0e223e7c91087ad0e0e134c26185c90e1e05ec78f810b00da01d4040806300ca370c6e2872b095216e42e185050f0e1fec2a5877304c60264019834105023e4c092825911b6244c147522b84b20a3a909c08b2425235646588d4a45348842a881751e8605ec78f810b00f6017c2698dc31b8a1f0c7e590b109c215a42b6856b0ac63efc7e48eeb0b9212341009229095248ac46b80cb0112022c74e80bd05df1e3c3b982ef0dfd48ae085806323dd48a678f806300be146429d8e9d011604948e680aea44f31b43298c9aa44b31a43298c96a44318740c0817509a648847df84e109aa3f2c7e084cf0e221c3c1c951db824e476c0a152218c3a48847e184d321be1f0c858522380f6167a910c4d309ae13747e090df1f7d487e1a38032a43b0d04019521b8fca0e3a90cc8a51935485e638889f18e9485604580cca427032c90a88d48be7043c0c6814311d623da2c6c06300be134c2a884d70b1a138c7e08fc5091a13242f085fd0bee3d0c7e485591dd617cc90992171edd484e04e80f901c117ce6e28dc309ae3f042718fc509a6123426485f309ca3f2c74d870f0b921fec2fe8f430bc2015c022806300ca0bfc90c8f6f013a046c01982572426246c07c8ef7057e23bc0ee808713b205ec78f521989ae3f042718fc509a6123426485f71f9217f47a185e100c6017c0c19217821e07dc11b8143242223a474e9215919602ba909c4d309ae13947e08fcb1d361c1c388828d1f3d484604a80f501bd483e3fb87e907214836287869b0c91482e15b8280a413207409d920786da0dc415c827ea40b20c41c65203820647b289dc045227548066028b8d07da31028ffcbf507d22dd25c0c3f307ce2e028fec095017947ee5c583f1187d47e641186150cd617b28fbd027203e1b047dc51f5821e05028f9c17906ca0f0a8f8c093019547be4758140a3db05f412a49a39cda38343848e86917f22fc4d18728a3d747ac5d283eb16fd47ae1fb83e918b547a63fc860a860b0b241824f0d89d2)) (q (ReplayFast.packedGroup 6 0x1e0c93b51dd9076477290ac0e92429478e15b91e2a0cf2064833470d904a1c324ecc15b13b1275e41a89d693a30ac44e849c190622702144c83705114bb607c932281eb03d4976499188ae26428a9c81b22a5437e27490de95d713ac57541238eb6048a74dc4e91d3539be0218e6ea7e31ed406d831aa7df112c93c53cd86824f328b8c68722e14fb620c887ca7d720ac76153e98496092404349f38a121974322443b887627ca9f3c4131dc94f9641d8718a2970af48a553e3895200ac05e53e1856e09f2381c8190e0524d61f389348ba717042e987faa7bf179c0878144a7bb08b480353db80960584460518384fa460c13f46ff901a1bfa6dec0f901c24c8c6de53d98d4218229ebc0fb0ae2089c82953d5855a12660b688c0801300f44ae88c1001212629e9c0f9212d4f461ac812aa73304840ed509582024e62052c2bf2129028e05280a30ee54f3e40c939aa79b0cfc01953cb8202076a9e4c03104fd4f1e083859ea78b15c49e1c0fb0b3d4f063d38505277f1e1c3b9493586724d0449a835e8a571df428086510a55385e0b88e16a77b20d4689513190da44c2333c7b308b222422e4c6670b9142b684890ad2777066c0cb90eca7731e1c2828959276f4cfc07c8a48a76b13fc29553b38fc61fac42a53b189d6132a346c68d16962d0c33f8b528d1b1a3465c8687199d1a36346868319794ebe2098eaca75b234c47380cb001605028bcc44922f14eae396885887ff0d0c21a83fea0f30d0c83c53a98b5a1a5432053a7874642fa9d2c787057e1f0c89d8544a7471e8c38a53a18fd61f8c428539f8c8e0844320539d8d3a224a91fc15b247d4e6e3c186fea73314ec05e539792260a2a920c97112360a4208ec11d24814e560459394a0e71e3483945f7860217da9cac0e9015d4e4e1a3811ea7230964145538f89da021a9c6c09326a54b2e11692caa70715c407d80de8bef1c24148426389da05fc2fb826291a31494468938284c7098c266538b828a4b6e90284b485df122c17792db09354e2627784cca70f13ec31252a984fa4aa414052e3a5c6091a0a3c8eb028d4e16085815b11be04929c1c0f10a4a02ba9c0c08d015d4dfe32d937d8b4e191a9bdc17f01ee09549b4857101c6426c35753798d521aac3d89377906e22429bac20b23814c4e0ad9312a497492c0ab53138216049446d88e726250e261239135073d0e0e1c183890ff54dce49c8624a6e3087c9a6536f822208ac0ab437d86fa0dd43fd4a178b4e190a50aca17142a021a9b6c7b11c8d4dae16083c2a6d313dc3124fc1809e3f0200cc0190042021a9acc017003e021a111c22326b148e64659238a6cf14a4057536589ee04142cf5363891e12a29b0c04f0916430a9afc2c10e811c5e3d68716a6bb058c918535b8132026c3b953598bf64d329abc6f909514d5618080c8a54f0abc95353538aae032a914c03924514d4601c816709c648a29a7c48b0e1212ca112c225212d21ee40a887aa69b05d48e0534b8b4a18429a4c5670ae61dca9a3c4d5091612c49a2c49912c225b29a1c7b1112d4d061f3841f0ea13fde34f8ff6a67f0c2c18a8772a67b088c8e0533b8bce050a99cc1010a66026c05e5337821a0d640935335854a0e6a999c1750bf6055a998c91b051d1806300811902ad4cbe01580e0a65b0a7c01480dca6570a8c12c8270a653169430d880f0bb54c9e2cf93258f0e1532991c09f0616038284ac10721291e4e3c987e1083221e2990c09d21d94c663b59318a63f0ea495b531d80a6015490752ff9caa1af47284de5a5fe379470a835b1ac14c6e0758d4aa6334c0c17e531786ae0594093531582b64c4e0858140a6231fa43fb83951bd2053c6a0530f8fd21fdc10c821307294bf697c8e6709ba3a026edd2fd1bb637fa986c35b23cd4c2e07a9309812a0372983c0ef260b023405653038dbe1b94905530184360c6a97fd2ff1ac60d546ae52ff86ae0d646f352fd85560a9c6f152fb807a00ec6f652f989ca138472e52f5a5ea22f297bc0ef01e6348291cd16b24714bd68b5812aa5e700e401e8d68a5e30d9c95b52ef809a012469d52ed812a0382961c4ed25854bae7428dd31bba1ae46e74e859d0a39dc35e8e7c9d0b1b4c3608e84a5d301f403d83c2a5cf020c04283c2a5cb18a46c852e39206239c0a052e18dbe1b84160874101060f0a95bc6df0dca4ada49ad08d12694b7e3758dc6a5bb05740a152db92ca23b296cc04f0096362296bc17325ab1fa43fa86e10dc61834305856909954b4e96988411086388a969ce29108a3a1a968c0d50b094b3e3f487f70dc21b9414f8455071d4b3696686d30d9a3a0a966ce7b0d9239da962d2c125894b2e2b89210a59319ac2d1862e9c274a9470952c78dae3972962cdcf0da2374a961c6e10dc617dc26652c18daa1b5c73b45378a6e4afe27884a8a567010495949559bfe35d41ac8e2880cf019c4aa849ca57b084c1c752bb8202167a95cc73d0f8929563f487e109f2295295bc2b9050148d60b182a724694ad67398e850bce364a959c113012e43b2958c7e110ed4abe4ce8b1707954ab62578e74a55706740cc803293231ec43528e468c2f0e7c4c88616a5531e3c84252a784b609f2952c8151fe947e62d191f8a5470d0c41d838ea5430d2416c83daa53f1c1415d9084a53b1e5417e529b81fe041c2a452998f82) (q (ReplayFast.packedGroup 6 0x46a683790f523514c0610e9300aa171e9c2c152858b1e4a125c8c64f0ca62e429ffc4a727fd46263d39188aa13196c50b51a9a35218d2a83c86b0a1e50e4323819921d9541648689bcaa031b6c3bc9500aa07198c0ea550190ca1e7c16489aca9c353844a448b5a9de1a1445a54ff8ad6509c2888584a9fb125c2ee54fb8cb63a42a7ccb1713fa253445b85a30d0222243a48634a9ef19bc7f354f58bc217caa79c785183953c62638610a9a31e9ca6854ef8f3a1a1444454ed8f3a1a2c44442f585d20bd43b954eb8e5e20e43d194d7897e1c52285c0b50a16152a03dc07b29ad463e063918ea9d30b3c19a54e78a1e1902a72c2c922a146163709184a9c71e9c9dc51518792454443a54e1926e0d72a6fc78729b1537636e879b21b547460cf91d0a9b7164c9e98582a9b3011401f854ca3a7474c4f451858b5a4612a6bc14b049e523aa6ac41310f5534e3ee8ee48c5b27a44f28c4f223a18b2a68c593225d533e0ca8644a99b48449eb854aa99713e42cf54c98306450aa12c865058e13fca1248c58ef62312256c4ad1541516641d9458a98f10bc93450e5887e43929b0c77b06720fb4934826b26c15316737838aa98742344d554c186760e8c1c65483906e520a3a6c18710ca46843a789490e9a18d240bc817082e21e2a5fc2d706354fde20093f6a97b1e8427f90f6a8831ea4435878728815136281944ca97720dca5cc89111261ec435454b7906e344aa5ad077035e41d2842c783210952ce14c838ca8071fe490f85130c915006a0094030c8152c60ce85150c9152be38e91aaa95b103c1d18486a95741e4950829ea953067c8ef54a786720b241e754a58cba4ffaa51c1d503b6025c0d354a1906e110468951b9885646e2a4fc19f2121527641e85ad02aa1a5c305521f868a487a748c1951d21526e41a87fa8c8b143c32254998f0a21da322c69b0c893a4634b8e90a92f19040dd8648a7534ea43b28ebea80f05bca0354958e5646b22dace390b6a191aa49c83b14ad5246157829e916b22d419552758ef649d2a47c23b046e027407051218f5244828bcc19322f152360c7811ea7e71ea49f9548b89de1822a44c2b10669521e34e8e46a14f21a43d990a6a90b1a647a2539d906e115c9ce54838d46224a2e4c7910b91410e2579042a9031f8443c4ebf8d2a3afaa3fc45726ed51f641b84571a2549b6210926ca8f7064c8e449f38d3a06544f954418a1219748a18e390b6b16cc2da94410ee550c63c3859328613f1e7848f5d03ce3f1aa3cc5930a0a1522a3bc5930a0a43ea723c4571c8d51d622b86a31c8d17be09e85eea8e750cc2a6547182fe09521d3c33b026e0e9c1b6546f8f561c5222cc8350f661a8c22c546d808a010c382546b8f66116622c8896a8d301ac0195467883e2c3aa32c6dd0f32140c4d645b182a616c408f54638ad60742a30c72b1d39208636e8820a8bf1fa41a18449281a068c6f481a121d9363641e8d8ca8bb05cc8a0545b8ed21feaa2cc7ad0e29515e0e880a905c9204641888110752215aa2ac1a52819514e4168714a8a307cc78a544f922e0a3aa26c7a113591c6602a80570e31512e145891911d95126212888484b7096c1c8544784b60a7aa22c44b2251510e0868126a86f1b74a1b51cb984a472aa20c2d705a600ca8cdc811233550fe22991c2a87b220c4ff543b8b5a1feaa1cc7b50a1e1dca3a6c74d189d50de4148c4e8e9f21944cb899d189e2c5c3a783d0a86b061c6fa54338eba1dc417e54318a0a152a8c9d193163e107c586402f805e069aa17c11d034d50b658f83e91609464e21084251781206e40d9192a14b1e1c852542b9072295aa14c08100f60cd2a13c0ff017950963c089aca8470af419a54219dd23d041008fbca52f3bcc7a682011fc1471e8e38f5903de3b228e3c1eb03ce3c0a894c40522510f7e16a83dea1e34a5c87883e0889f113c8e3541f918e26aaa0ec7570eca1512a0dc1db01fe34d2a0ccf011f76079c7ab5079888e41e2a0bc057098a00caa0ac34321ca29aca09c2b3053d42ee3b3876b0ee242ea8e1c83b2385504602980510475503e0c0838a9d4b3a9414f529f8e0a4a7c13e540d868611241f1511f8f6a447a226c2d5089a0f8aa05c17302ad502606a8580a80f04440ab46f38eee20143795405a8024aac32186450b6a500e28a8032a80316cc2898640a7ff142405d87950a994ff619e9090a7f741bc1e853f98a06461c44243f387e60b1455053f7a3761d9c9f753f5905622429f9c2cb0f121dca905d20b253941b6280865120d949a619c83ed24d14d86404894b12920f0449b86f310860d7230bc16d0c2d495639e92548e73203439c4c3b8dba30ea131d2c304c549c626a93608b7316e4938524782ca491a7efc8191fbd36364368d8c8927015c249452d8a0214b26e0c8651b814f5627393d48bef0a9c2fb42ef89b20bba929c0e924a5493e0b4924ea45b0b04916458d8082163286cc81921b14fb63c293eca7bf05849ef53d182ca4f4270bc0531c2d4cde0b29336a71b03b49c6535381da4d4a9a7c4e1269d4cee0b0933aa61b0a8c986521381d2484a919c2c124650a36153828ca49b0aa492651738cf645ca8cac83123294f762b893dc8b93105c2e4536f82fe4da29abc16f26dd4c8e27a9356a3cf0a8c8f353198eb24c627dfc3a91f7d27fe3cc89fea4ef) (ReplayFast.packedGroup 6 0x13e4ac75415a82a1b5c36a9046a82b3f6c3688fd6a2f345e464a88a71a0545e638e8c8f114e33f2614cc2f18521c74615444da2661134a0a9178a4334864ae0c8a3115622a46825219a432325c44d8c98a433227c90c55bf85b6068ca064c618a02140c63051238206508a47fc4f711fd29ae2758086889b1124776844922460ebc53582b30686064c22683e32b7e1d7c94855bf889a562c14f54838892520a841c5a5210550560c99414ab7b2a544538af6ab772a0c4518ae4a82b01cc22491230686055422683dd07c6505416784812845505603980172b5e56ea8bcca6b0892448c159883d068637a40aa917903264b9c974844d07c650549f482db2b77038411951d3a3a621d2adcc61b10a118ae4f0862b13fd266e209899a8e7f1cf439f8086a08b412c78a8557208956ce44d8a6ea9f320d42d695b2a30f143ca7c4833a9e620ca89ec7a700ae0144282913c906729bc41988a9294229922a9c553230d20ce44d8a728f571eac4198718ab6f1e9c3ae85650f89447e27684f70afd423e88f95a1211d56d67f187091fa5514e3969452a82b05543508449281a562c16d94150b5e53c2ad9c05300ae1842841c80f210556c64188956ab5f1a8411b538f80ae4e3aa6cc7710ebe536284fc5050a7612362468582969f427c5a7867d19dd427e337867116c1081e84f8206950f27e4376877b058e0fb454348bba68222ec1f955ad8b4650daad5c66303b556a63f587f92a8310fcaa04221871a08841c855a781ba425c8ba55a583c23c2aad1c5a70cb63162a7cc7b10b11461620091b08e971a042d194f923520f444fa874b111125d63c2897493cf279c8c28e930a2a500aad0c4eb0999567e19c880722a1516e413868f11111926435945b0c9156764128888ab371fac31d888eab3338e443586430c8e143c28985150d5e487c41b87faab2f0a6c9f255958a2203642c455938d0e18c205ac0b50a9956463ea87c90f9e1f5c6b755638592558aac7c6e10dbe1d02462c6db10ca0b1c46254e18672469c1f7880729c1563615d827eab170d2416c83e29df73bec7d981e71ea95626200927888771e9421d4ee785fe031c0728ee6ab0f025c019543b90d650eaac2c1950c8d560e11b809d0475560640e804300820dbaaacc33b2ab155fe2208894a8df1414a37491184b224448f3557990ca55e2897c7a5225d55f6a508b30aaf7061c8cc87d90c5d51ce3ca9472aaf31a1c0c38503289a252c4cc957d2341544633d9578943f1b6c3bc9511143d55e621581870a0655ec4a589992af155f63ec8634aaf710ac16490cf110923ee0c38503213223ec87a906f2af318d43ec8f94aaef0fc45c7557589de132aab5c6db2ad555ce12e82dcaae3229c63a549da78e1f1286ac0f9061e522265ec67b1979279ea4e90d509da279aab7c899166155b63d3857eaad71dec7905135a26a0e6aab4c4ff2a01559ea68943128ee03fc885556583721512ab1c42b07994776a7884c7220647740a99106aac31dc42bb831aa89b0b24a26555f91522cba3a7c74f0c69556e21f955aaabb11044484dc1a23a42346e0555b849a52b2222c4451a2550a6a148c16aab30e8c8725557901e2152aaac80d0f4a20ac37e555389da133262cc50f0d32190262bc4a1294930f62ea81c10bb52ebe5d78c592aa630f444d8c56aaa72ebc4518c5898af4ebc62b54bb888252ea5d7d4a1187a22a462b8785294230f44548c1d18ad1bf63c1873315661bf43e28baf10a555462c986a8a85f028ca17554f822a02740d3554d8a76175aaa5c69d27d53fce4058ff2aa931a947b8520d8b4e06549065547832a38f2aa2c4451271550e22b8894aa8305241d6838ea7cf202c9f3553f8f06141425385930cc61512a1cc2d328713e7e13083908527055441e86a101b6114c11d81031f3e0a4ca9f927d0c1612ec3fc89cf071d54fe0bf808709da13dc2c04f9f88a61a847cf860f27e2130416b921eaa7b12ec2c0553b8b4a186c30555338afe160c06d86aaa01f022c0644467847a54cca08846708de403c15e88a311521b5436b9037206a060427b8107010e225457d87c1183954ce233846f201e0af445182430daa1b5ca999037206a13dc0838895142954e63c29537901621daa9ac4f3008a014407c914aaa67119c237900f030254c636a9036aa5f1414a96c5930a8917c67e586df21b217c483350b390c6413c2d190b2aa5704ec90ec81d06e145562039153827620748aa4dd58b4619fc195481b9baa4c1a13dc4150276454c13d881b09464872a94c10b2451549e28089acaa4b0fbc1f58c06aa4725dc29554af8ef652ba890c86d224150e64359438a14b21ac852537b84364deaa76c82729d946164359184a29f19748a754798f0e51e2a2fc76b28bd46ae3bd91aaa467014491950d1a146021c02885808f1f1f94868427b8f1e105409d915304f60bf440d84a301664f329f6c66527d954863959010aa3f523c07c823aaa3b0cb469a551b888a1a7444a44bf8f061cac25f5519a2e6545e605894c897f20e43d191ad0f8a1c5419984bf0b3d545627b859eaa2742cc4d453a58f0e4e943e2546f8b2615faa36c3ed175143e641990fd28de19a487c478b8f1651b29fdc2c327f5423e06d908ea76b163c9da551189fe37328edc10b23b5543e16483c8a9e320e4a784e918cbe3a42a86c48d0951))))) (q (q (q (ReplayFast.packedGroup 6 0x111c8e490791bd206cc19281ad044230a43fa86df0eb21b843f08de1058229c43a084f5196713ec2ed4a718766495231fc63f05be1174110876b0fee29c41f081970336508c37286e300e651a2538c63f08ba0884538845d05be448a538c221080e30a46f092e1109e1f0c962463f88ba0884614876b0fee18fc2058407146228bc538945f07c62c1c1bd8cb31bc235e46cc92e103e60ecc39f80f91a6532ce3f487f50fee1fbc3f081bf1b6e03dc8f6463f88ba18fc110817d0ed6435c60b463f8fee1dac1f0822118521d646f0863f05fa29c65188a2f277518fe36f86e100864c7c9dd807126bd185e6bb8d3103ce36622a7c2b5053d088631f861704424c743b587f70dbe1d643f095f90a9e0dac5388c8f19362a546038de5022243b46598de704d62e3c6f7c0b305f932ce6038a950ec21da43fb87592a4a0fe462190ad171d29c65388dbb08d636fa538c46d2c05153e2a7840b0fee1fa42a795ef071a107418f95f90c2e1da43fa86e11bde116cac08afb14be2bbc5218a711966055442f8807234e0ce4a4b8ac7129256b456b454fabf2185c110931d0fd21fdc3f0854f083656041b781b3026207246a095d121aa57dc1c64955856238b22a7c61722ce5224afc863f04424c7461487610ed21dac3fb86e10dca1b8c203927907c650344e8854f066a2db407380ff020e4bbc6a081090222054c4aa81d32712160c32d86ad0d1a389c6fd8d731bba39f473981690552135c914454fa9121fd436f86e30fc2021415f8955039a072408894072baa3a2c69585e11e5a1544a1884a91cce1754294854f268e39d24aacde11c5225542378c06a91301dc0398334a4f34c743f487f707aa4eec1c680732911459e98e87f50fc247248c681b3277601142ee463f8c2e088437086e522ce0ac414f831f0c7e38ac0d691c89c571fdc3f0841b037e0dba31fd1670dc21b94158829f063e57e41c381710206185c110931d18521dac3fb87e106d649e431f80872c26277c7228e151c561cfc27d8e3b08ca211464c56138dbe326c5d48c3118be0fa4af58de6a2cf57e40b886170fd21fdc8b3838c925f2ea462f83e9193518fe57d8a5f152a18fc4975611a7760f82040c07d01020952b07c1710f71185eb078616abdb57b462f560f8fd21fdc89d960d88fa0e32b05c8a5174d58264528c2e8c2f581c30b513b8dc21b9489d56078fd21fdc37086e508ea0e3489dc33106460a7a30bc221263a30a43f487f50ed61fdc36f87e106d646c4afc8331065a0c8c1998e2d071a107430b8ba1175228bc5bb8b6b17061ddc6f282c907de05bcacf8e452202192c89d84fb0ba9185e3fb87e906460cc4716838d087e57e43b591b10442117498e96071bca0104a03816f0bc2440426986190c2e0fe41f68c5e8c2f379c70a8e3b0552211430b56078fc208843fb836b185230c45fb83f11c8a36fc3e196058dae38da110c043263a1fa43b087690fee1b7c3ac86e52bf20adc13f831f065a38b41c6822102aa42b422d55938a06564ab01c46f1c294b5e6998d3d08d234fa614c7e90fc21c6c96b8853185157eeafd8b8eaba714ec25455c59ce21b347344da18dbe1b9402182b71b4209fa8bcc6e10dc617f4266516782061ee2110c6e10dca2744afc931d0fd21fdc36f87e126060bc48f1836d0222501c9ab82211a81378e6f186eb1c0d30a636f8c2919f61b8457292d70e36459a614d2d70e361b7c3709601185234048b3d1792c064b4a614d2d722ce1c7461492189bdf4c743f487f7063e0ca417b8e2d2ba60e32614c7e90fee1b7c37086e50fc20cc4191832d04fe38b4ae2838d086a11d462e836b07e237bc6145603abf205d498e87610eb2440427b87c4ac032bbc38e8af6abf70fe46f755c5974e1c745d152d7872e459c38d87610dbe1d6437082bd2bf658041d183ad08fe0c8c242832d066630a43e295c51c5a580c67b92d7132a2e8427b83f913461b546df5603ac0a1c745d79603174558165d38c5d2c070fe41ae5601abf6486296bc6df15ce2b9408382bd0fd21fdc3f786e10fc213ac4ca914b25ae124aafdd1670e361d64aff801b2bf557fe3f0898d2bfb22a454b55fb8e3629563b087590f8a2954083894ea2cf1c6c3f487610dbe1d6437087e119fa2bf457d8d030e3a34143e2892310a629540839166abf31fa43fb86e10dca0e3c4e8920eabef08ac22d52dfa5be36d2afac1bd03523502af9c829216557c63268cf0aba71fa43fb95ef063e0ca41c8845b2ba6053c1158d40abdf0c7c1948e2cabdb57ac5d483ed1bcd52063ac9480abd733f41358ba8abd3193c3298ca6816b1da43ac80b4abb71b9437195daabcf1d843b487f70eb242b2af0d5e1180d57963ac87e10386071443f55e380f201c43f487f50fee1fbc3f081c1035e36daaf0c26b1bfd577e0e28544abbb0ad471642158fd21fd43fb87ef0fc208541078db6aaeb1b843719574abb74aac71c55d9835e0f8295ec7e90fee095410c92bcabaf19ac64355d5836604cc0e48d40aba71fa43fb86e10dca0a7c1c6822108b557463f487f706220c3c1c642f18dbe1b9417895cf856e09fa3dcc21504a90d7619c8809058e09ac55087b906b957366fc86eb1cc1572e3fa87e12b9313cc2ec481b9b8e34746d380ef02c6206a990c1152641535e39794d6ab8f2bdc4528afaab8b1dac23f91b0ab87) (ReplayFast.packedGroup 6 0x134a6f8dc708c64af46b4816507360e741cc883f272e22ca95ed3031bda537c6e38463054a0964145891312760e5c14392bd1b0e057ca61839ca57b05dc08187e90fee014c088838d25c211f495e54df9cba03cc0b48ded04b24bec152804d0516244c49d88b325fa50f4237839e88c70d349818ded06b2118aa61d4df287b20fc31f84fb108a397a9cbc4d30c7e4bf2926c1a9022250f28f3ce5d054a01341ce893b1282244c145800504b2230c6f692fd09ae010c15b90a31cb50e6615294c31bda09649cb846f1b8e0e646a380e91a3a11acaef439988de371c48594c31bda09641cc82df23ce4934231c3551ad206fc717439988de371c48583991276530c6f6805b08ba0a942318e4908be0e747178359037e35a2231c219062250a21ccd4c301ce11741cc8d872b5a371c23180eb01de39246a38d1d04560c4498455adabce351c07695ad1cb9579e0b895e18426305aaefc1c31c5d530e178846b1c5d0e661cc82a51bda09648f3828b05be246c47794c31b8e56b472e80f11a3a57040768d46ab831da43ac95df0ad556b63e194df9086399aa61c469047e03bc71793151a3a07246b45497a5e24adc6b4834d28db058c093546986ce0b7c056543d80a63502a06c2e123cd4ff60c890eca777398c44b9399910e03626f7c76b0eb237ba970c0412be94ab644f88a319154a4e02095d4a2df45bc0ef81e11a5d49e602880550635469eac08a5ea2df35e40f98d32a2cf010437286e3013a044c019515f830e19c4327916ea2a30b1c8a849b5a11a26d25c1cb8318be51b4618515d9afe365c3848d88a1af1b5472f50ad9c5239a26ffcdff1b9539e626d84d91d0d14de36f86e30a6d38a674087091c1537fe6dc87091bc136ce27084e71cbd35d66f6932b1c0d32ce72d86eb1be130a696f8de096ef1dac3fb961096df08648f64a95924e0b9a492d1ab298649a23a0c4fb0c7f0afcac746038eb21f8443c81cf10ed0366a7980d8880b1d643b087c486cf1b7c37295ce844334742938e5c81b31fd436f86e10fc2088406c82c106ce18fc2028741124a47cc65944058c7e0f94202836719361b7c6478777152a2a5c06c822118520ea41d9873f180e0cbc1928b8f179a09ac8d582c50c0518fe2028367152a326c54b86df191e0364110863f263e0ea41d9873f180e0cbcafd463fa4320d9e11080d905821dac36f86e1075e0e8c3a095c309f611fc19691b106ce2e0c71b8e3b090a1b4c6df436784420e8c61892b70ed61b7c19691b12bd90366202822118520d9c06c8c9b074611fc5b78e4481b30884614876b01b218fc1d1847f1c8a46c45c1463f81b210141108c290dbe323c5c7863f256e578231fc63f0441036620287610ed21fdc3ac832d152e2a54856822101b218fe1d4921881b310146218a97044230a4a928e4501b236cc0db863e81b330a42028c432a4a39141108a9701b237840e1863e81b330a41b38d75030608842028b77166603649898d9681b3101454a86e1192a2a5c61487690ed61b943718155029e31fc01980b3014e036426892ad18e92dde0f181df1cb20dec6cb436784420d9c23f8b7704420d9c23f840518520d9495b8dff0dbe323c603826b171e2a5c02095e696ef08841b38365080a2a5c0e4863f960e18fa1b3c405044230a43b587f70dbe39141b392b71bfe2ddc0d883e11c520cb464d9525188538a65c195eb18612e0e8af83f907e22fda5bbcc2904424adc6ff8e45080a1dac3ac8d2b05fa0b845c78ba916ee46c48ae43679852391420282210ed61d641d18367193637fc5c18d2b05fa0b845c74b83952e01043b587f70dca1b8c95983e118860fc45c78131016600ca5b7d2b716de30c2202d5c111522bf420282210eb22e0c07f8a70970722a411083a918624c7c202845d18522e0c5b78b6b1c892e0e4548221075230c457e840518524acc0e4876b0fee39141f083e718bd249636f86e1058224925b5c0ff05ee06dc20d91c9284524d668c8e2f0a4a38da492c4f50e81101622e8405243118fe1108c290fd21dac3fb8759256e4b8431f82fd2bde0af48a0831f23e605cc6ba83951b2e116c0ee93128c7f106c4929612880b101422e822118521b7c3ac931f07620ea41d9863f126a0b7c20d961307ee39146f3873d14e226541358a60926b0884202931f075218fc22e8935063e2e0c5b58afd160d2e0e11083a918521fa43b087690fea1d64370884f14e21f0c029805100ae29845788a4514e6160c306934115722b24a1e894a96d70884aff8b078eb2006c52a493584420ea461487591462106c5d48a71124b277c722463f872e18fc22e86df02060c94197841b16d62e845d48b771706107c1648777100a277cacf89350c964e6231fc45d05be106c4549612880b08843b587f70c7e1014039806b124a4eec1f083e306f601ac03987e90fea1fdc3f787e101f2041c6db81cd0ec21d643e2884f2599249603f86df0dc24d7c3b0875925251016492845d0442101416f9422880b1174110876b0eb22c1c0218075145e0bf4202801b22812c1e31f945f1c52090c5834e29844238a41d493fd27762bf44538af89c53102c98c49258fd21fdc22391c91bd224949dd8e27863e28ba492c7e90fee111c6f491c904421da43b586df231a39e40cf93bb29be4adc52f8afb15ca2b5c552826b124918fe3f487f70c7e)) (q (ReplayFast.packedGroup 6 0x397c6c3851905be4d941bf837b22464fc460b4063819e371c1a692b71bda0d6c71784810e36018c0be8da7019234745358017119600e48a0883f051603a46a380510c061e4c583460382fa43549878c1685170aac982826b117d018e05880cf1b8e05f46d380c91a3a043400b916b11961b7c02f8063260a0a2c09382df1c5e0bc424082bd0f86448c6f68e6704d624ec4ee95ba819f369c0648d1d021a29ac058801722d6232c01c86df02c603bc98394970516049c16f8ded1c5e09ac13382bd020e1f0c23f83351cce277406c92ad2b7620fc1d9893b117d03266d380cf01910e763e18e668517043400b916b024e0d341ad92b71bd9033e058803f021a005c8b582bd019e049c0b3815b1cbe361c27b8e16819f1b9436f91e31bda0d6caef40c99b4e043400b916b1b8e058c093834d256e37b41ad8e2f08fe180c5b540b1802e24340678e0706c6232c0588d4701923474045828b1b8e02b416f8367073a37b2145c0b11a8e032468e808b002e24340678e0706c601341458e5d119600e40b194691bda4e5415188c111ae44a40f682b31c9144a62c780ca8567480c1bd8d86819302c46a382bd002e24340678e0706c6013414580390dbe1b948f180ff1bda0a8c159847f05ee06dc19a8da705fe024c0e18dc702c6078446088d701910ace37286df23c637b405880cf1c0e005c486916b0ec21dac717835b261a0b7c15980971b4e0434093816302b6371c6c3848522460dec18d42b38ed21d64a138545037207146d38dc7021a51b2058c017121a033c703836322d6014484b8ded0566371c0b180b1007e02548768109103638bc46cc35b024d206e3b4875905ee073c2a2856a816300e40678e07002e24341b190971bda0a8c145804d0566371c0b188cb1a3a2364717847f22520b7c40d80b10442490e0dd8e60a25337b415180f9057a0cd417f908aa12f014415e801711961b7c3728043256e09fc8f1834d05be347491c930502b6369c9908d868567005c48680cf1c0e37b41598d1d073b0e7471788d985c24c321cecd1d002e24340678e0706c6232c0d681c71b4e398411093808567070cae082b31c5d0d8e72e86df0dca03b407880f31a8e34746e381c323c657047178ded05670b7c98640cf851639741598e2d019e03b41878d468517134c14540cf819e0dfc6c3815b14d600e446188ed258d033e1598e2d05fe0de4724837f1b0e1b7c37292c711da23641878d4703fe403c0678d1d0aa2155c8f18e5b1bda55d41558e66802f04843fa87e111d2005c1bf83791b0e392498a81e903ea371c6d382b9835e1772152c2c1109e570a145c6df0dc2397427192fd1cbe213c9af42639122036200bce070fd21d849ef837b1c92005c9dd407f843e425a00bc37b1c9224543fa87f70fde1b7c37086e3002e01840b181671b8e397c13182172666396c013807f1cce213c27d935e80ff17dc3848d47052203dc921401786f6392448a80390dbe1b9403f839d002e399c97991e7051609646f68043256e0ae413f8363225238bc1528d4701d2537a152c0530dc21b8c9908da7078e2ebc3848e5b0af61814268428ba4a20a3c1458d470e120bfc11680e30af6396a00bc07f06f639240b98053009a2454160931f1bda0964928828b1a8e0bfc11680dd002e02549ac8d1d09a60a9445e531f85821b7c3728043263e021cae184d31cba22f407894de873b1b7c37282a3054e37b473382f123c61f0c1ce8d1c80ff05cc029807f287a0a8c6d08deca87b039c03f837b1c92013448a86df0dc222f49798e6726be4c7c4278ded1cbe096427192511cba03ec6a353df91d21fa43fb8d87072a480c98a52fb8bc21b8437185e50bd6397caa98e5aa407077423c92031a8e03e418882251b4e077c97cd1ed1b8d480e0ee81e72406371a963c2bd06f238b41bf830f1c92361c6a381ff2629479e02682a7117929ae026804b1c0e0dfc6c3439d9c5e02a43ac87e110f24b1c6e3817d090a040c1ce92b722824c646f682e106b6286c92a439d9cba1b7c37083a926be13ec1ce493b9b664be426d8107271e396a3dcc1710f710e7e0818397050e1fa43fb839f071a0e443dcc47d0f71118e45180d8873f0e5c0b8920e873b1b4472f4399838e21e2152c0f101d239746a38051014900161528287009a1b7c3728399008250f4a6192fb073e371c081817708c629ac8f3839d1b0e24ec4a088e712260a2c0028259118637b415b91e31a3a03a46a3805122ce23fc0438da71cbe13ac9ef8e5a873f0a1c1cc92fb298650f4152804d0dbe1b94237839f12762504489828b000a09644618ded01de537e8f18d1c94d70e640b78053050e4beca618041054a040c23191e7073a029449d8e6712260a2c14882590e1237b472d82b714d54bee1cb87e90fee05640b4815f1b8e361cb0692bd8222014caf092e0a11701346f692fb04b2422a8f3ce5d072e1fdc36f86e50fc24af41a691e701e603c46e38d1d23c6070c1b5543d87320e5c143920f09a601043f487e100a605bc9798e670c7e0294a1e885487330e5c3918398a87b45e472e84d71cb54e5ea6183a0a5e7134c6d984db1aeb45e472d47238fee1f84178836d26050e666b4816525e60a94143804d1bda09641ac828b122a244c486893b1aea0e6c1ce8399287a22cc3918e66a57b0a949818ded04b20a2c489893b25f6) (q (ReplayFast.packedGroup 6 0x4b8249dc8731b7d24662fd86a8920f348c69086b91a4d221e44886a68c071b7c37184f12ba5178e7448e710bd636422bdc42d01b1134e06c87e90fea1b8474d86112222393a237ce7d0aae39ca1ced2b5073a178c2f28d88873b39b42f58d8e86c705c49ba422f80a604541b141298ab2156c734401789da45e2002c0051ad2005c72f812903821b546e34129802e11ba089c7e90fea02c602980570c19005e1178dc7022604a42fd8d87002e02c2117c22f00aa381c0378071022604a42fd8d87002e39849618e5b000a35a43b487f50eb21b843f081a9037e191c43f84e30c361c24ac78e66845f044c09485fb2bf2044c09485fb1b0e005c0028d69008204cc87680b50c321f8497886e1245a1d843ac87c5293a16648a54113800a35a4269839d0252134c9618e5b045e381c3f080051ad2044ca03817b241e4bc4370922d1cce1c246c3807100a201ac50686251a8e079c1d792f889c72b3c3278aec873b04cc0028d690226501c6c380171cc204a436786cb1b8e39749bd92e0845f00146b48113280e361c0948055073a134c0bd822e89a700146b48113280e361c00b846f8fea1f842ea4017800a35a40da8016873b00146b480410dca1b8caed92ab002f07046d38dc7073a005a117d4070fd21d84355822f06f22242117c7e90fc24b3c04282b510a61892089c129000a35a402087690fea1dac36f86e10dca1f84089805302de044410b933d045e08b48768dc71b4e56fc7248d47014e072c0e480b31c5e0f1c2308baf0276175414192c31bda396c237837f1c3605a492782a906aa44d2237c7e90fee1b843f08e07071a1c249168e668227361c089846f1b4d044e09480051ad201043f487f7022606441148de921d911be09480051ad201043b587f7030611bc0de81bf0436087471783e11c920f1c09988331a811206028918088df371c0ee80b1002f057408780051ad207340e58e2f1a3a005c98391ef11990e7e0bd9368873b00146b481df03ce369c0648d468573044487642b38ed21d64a96426d92322502110c7e90fea1ab4353822d0c1908363ac92b08253398c0948e61000a35a43ac87e10442083443f42218ed21d64094826d0a9a34747318e610442369c31487f50c8200146b486df0dca04ec15982831bda1adc6e381bf1c5e0b845c88b9a856704a40028d69027639841368e63263208360df820c84db398c0948e61000a35a40de820c844300146b481291cc2398c0d4820d8d6e371a094ce63000a35a40e086c31b8d0326028916680c71b8437195a0802f0b7c17083671bd9001600280171c360484154820c800b005cafc80051cba005c70d81650072014c03180c911c20acc15c8d47009222f4465890d025237b41ac9337024e369c084801104da0d8c68e939505c208849218e2e86c71b94371803f2b0d0ae606488e1002e386c09087231bda4cdc6d3821f2ba24f4a159c0171c36039c07680f101e6351c68e8dc7073e02541098e07061e0372064c0051cba243c06480ed06c6351c70380cf8562033a064c0051cba018c00b8e1b02ca00e4461804d0092381c6a380c9010a033e1878e2c819300e40028e5d00c6005c70d8165118601246a3804f1cb61b8437184cb22f215ec72f86b91cc5018e26984e309ae35d472f4005819e371c00b8e1b08de005c0028da7021a386c0b28063024e238c4a180c9272d033e0028da7021a005c70d816500c6049c471894311b623cc06487610ed21b8437286e3020a0e7c70382b12bf20a7c1cd81712ba2117412a8d4703ba085c0aa8e4701260634731908f2221018e00b8e1b02420d641064005800a018c6e34005802e386c0b28121000a03bc0758d1d1a8e1c8c01f81b700a24f5c9908de51cc6361c97d81eb23b5001600b8e1b08de0012064c2ad0739001600b8e1b02ca033c12380c91c92077437086e513a2381c00282ff27a6351c0f781e71cc6361c11190d6851706e42ee40cf802e386c09080cf041b1c8c6f64129802e048439140cf920e24fc0b282a906b20e6a064c1f103da398c9eb8d4681631b3c730406382421fd43f082b8802f018c00b916b0dbe1b940588d1d007e025c8f181b71bda38bc1ad81ab1b8e058c0938109021643b40298d868163018c00b88cb041a04a46a3808b015a0b7c1b38ded05c238bc067820d002e232c0948d47011602b416f80b1020e0af41b38ded05c238bc23f833505fe1f0c73382ab019229ac8b580390ec21dac0b181270216361c97988c11186235c476900f258e0acc18d4129841a032405887c31cce018c00b916b00a2425c04e8ded055604a46e381632472049c16f82e10212042c71790ed1b0e11fca4492f321aa0bfc8458e06841b018c07780e91b8e351c094c17d090a083460b40c980c60d3495b8ded06b638bc06480ef019f06b46e340c98162041c031801711961fa43b080c9015a022c6a393d71cc6223c06c88871c920c4411240c9869a4adc6f680b10f86399c1558a6b007209ac06481590302397c6d98841117d03261a692b71bda0d6c717847f0162041c15e82df066a1f0c4ee826b1cce0aac0318a6b00721b7c8a0883f035a371c0b188bf2b7624ea031c0b101921f0c0318e668193005c6d3810d22d604a2031c0171196369c0648d1d019e371c0be80b10ed60d3495b8ded06b638bc240806300b6059c0ad9381260a) (ReplayFast.packedGroup 6 0x172c37085511d36180c29b8263073a1da43fa86410fd2183405f86df0dca24fc0df813b00de2aec55e93190502294c3368a2704d637ea131c5cb0dc23a6c3fa87e90c1a14dc3b087690352191c35386a902cf087444840d18dc2154474d8dcb0aae156c6e78ddd0dbe1b8c27884a90a32180c6879395119a237c29b87f50fc203446ac85d903a648fc1118d7881a3180c29b85cb1ba6343c07480370bee1f0c6f040cd800a1b7c37086e301a203346e58e9b09d212a428c81670a6e180c2b48dd91a1e377490982011af245e43588dd282cf1b7c37184e909521b847868e9b017e1d843b48dcf0b0a4b0c3028dd31af2059c2a086c51bb1059e28c87690eb2343c2a593950b9e23349c28d58819b001436f86e302ce13c430184a90a321c8468f80e901164e5446488d3019a233446f921303ba041405f88d51b12014c0b8893f1ad6098c12a8e4b08f611dc70e8e3302ca0d5c09548d5a72a233446f9253247e36a40d48d6a8e431b7c37184f109521b842c8c5931d3512660c793fc82cf02fc00287610ed21fd436f86e10dc61f840b384f50952126474d85f311aa161224cc00502ce02fc3b487610b061b7c37184f509521dac3fb86e50fc22dec2f990fb128235acac681ab038657946f890a11c660f845834167817e17cc24c80bf0ec21da43fa876b0fee1b7c37089170b0639d46b58955038a29ac28c81ab0176070caf286471b5238cc1f084e502ce330c5d783f1172d13966608b9507e231220b3c03909ca03b402487210b22261c4c2815b02ce234c6c48e6d23e207740fd89191ce5255605f89171ad61da43b08583093203b402480450dbe1b8c68f808b17de12a45358071010a13cc73681672bc606bc0e38d411b522ddc084866524622b3c47082df119e02b248bc7610ed21fd436f86e10dc61f8474d84e90b0a12a446ad2c31f85126605f87610ed21fd436f86e10dc61f847348e9b09d23c342c284a92586181428c8d8b0be635b48d2923f1a422384467939481a302fc00288d5122e2e6406884990be706f40e0894089332e64068876909561d8405f85830ed61b846b684991c9a17cc4aa90ad1c160c6c1808bd092ab0dfc6c581ff262517ce3b484ab0ec202fc2c18e1f1ada3a0402287e90fee1b7c37087e10e4637cc1b783591822303c5288e290e3a0ac4609885709e62df224ccd6d0ed21d8405f85830fee1b8437287e108fa274485684991c3e1c8c6f9836f06b2304224cc6e1155e040c02289cf09e61fd43f085d9038a08548f640d18fea1b7c37187e109e214dc08284a90a3203449ca9213119a23240ee88df11a6485424c85d902fe0954131848508fa359c70c872327a237aa131c7e90ec2098a24cc0d10dbe1b8c27884a90a324e5446488d3242a484c3f487610932098e20e843104c512660bb85cb01a21b7c37184f10952146490981dd0c06041405f8045093217cc24281a9026604ec6a0806f0fd21f8442883c28be705dc70c847d04a912662e58e7901a21b7c37184f1095214649ca88c911a6485417f88cb119a03a401b8049008a1b942f98e171c5a04ec1408ddb117a12640af8d8e8be7012405f806f054222f424c815f1b1e0444970420f82b654a2068c6031a5613c405f8045041e343404987b901a2016c06588d711be23ac68e8d0b00a635044e781111a2e059468440d18c0614dc6928105008a034417f89551a2a1c241808d1b08fa583c23e8d0d0f72024c05f87e90fea1fdc3f786e10fc2342c2f98d27043a283460b81771b6d17ce31485eb0be5083e301853709561fa43b087690fea266c9cf820b0422083c2c48d27112e134a068c603017e011468687b90126034446b88df11d6347468580531a82042408881251a111ee608281f903e6346c3dc8d0a9337180c69585371a4a1b7c37184f1095204143f4876b0fee1d6437287e11a8e06a40d6899b090a1c8c94e8d192412214c68b8de510e6210c6164d478fea1f8412a81a902fe176268ed23f021e342499d8d1c973312ac05f8b989a3b172c6914b998dbe1b8c27a84a90ec21da43b587f70dca1f843e18b7b128243ec0d595e5038606f42c191e307c20dc471b8d6d160e37ca26cc7690eb2152c07e90fb0669126626c8498922f1b7c3718dcf09e214dc30184a91a1e146401b808b01d202bc46688c911a603343e188df0092378426d85f71ba6172c6ac923f1af2245c6dd8165055a230248bc37f1b720c041bd8dc28bef136c48b80490fea1f8430993d50bb236ec9788db505564f6c6bc837b06fe370c2fb8db891ab00142c586cb11aa37642e192c496f71b7c37184f50cc612a246ac6cb11aa00125b5ce830bce3642483c3f110e923563b484ab0ec202fc2c5858301da0124022876b0fee1b7c37286e30fc22dac4a085c3035e071c0e080a707c22fbc254866500e2020c04284f52bc600cc0848acf05be4c641b68485182e077410b8907011602b446a9352959f1fdc36f86e504fe48245bd8b991bce37dc56793511bca0dfc6ed4b99960e38ec72282ab26a12dee6848d631aba0b845678b9907de2dea5f7c0bf0cc625025b5c7690ed61fdc36f86e50fc206ac0e295e5038606f41f08e3f1ae229ac87d92070dbe1b941418df9160f0d6c567cbef182a0fc45b84a6b8fea1b7c37187e12b9212a24a0c7690dbe1d64371854b095201c4ae5893f8266)))) (q (q (ReplayFast.packedGroup 6 0x4cc2f980bf0dc61b94029803301121b7c254851901161b8401b806102d6084c6a68d2325e20dfc0d580af1bee38344d188cd04b2513a01bc005008a0a943fa87e10bb204e409985f3017e014caed9163011600dc26c86e30dca001402280530066022436f84f1095214643fa87e10bb2180c04587e90fee1b846a080fb0356021c2a082a10416501c30393dd0b1a0af41c6420b8dbe08b41c38373041608840278e6d0d9239c21c3c7e90fee0e34978820b08ee088645e88cb015e348c35e8d26806f014c00281330c06022c11e80450fd21fd4370837b070e00dc6a081ab26ae181c2b893dd08aa088201bc0c9036635546a68d071a7a4b5c97784e7006e211c37740bf800a0a9427887f50fc2176409986e30dca01142f980530066022436f84a90a3204e48b1860301161b8405f929326320a0c44385b10b2215022d8c20b01d601242d89395119a232446088d302d6084c1bd837f1ca238340f69354910f014c1508b728be7001415284f10fea1f842ec813922c61b7c37184a90c0601143b586e50be602fc44382830e165754905488781161b8400284f125aa3c342a084e325b2180c2d880050c06082c04580eb0dbe1b8c27884a90a3201149ca88cd11820a846ed805516e517ce15287f50fc2176409981390be5136606484d88e434c6414145f38116001430184f10dc24b5478685410b62136404580ef006e1b8400284f125aa3c3496c86df0dc612a428c8603008a1b9402880fb0066021c04482a109c622f446580af0b63348c3648d248a8339e473684e71ce9138e0b5815d1b1d13666a686c91aa111de027804d1c110e765b58e70854b4b34045421382d605a4711420b807600dc68841c381e64c6a068c03900763572066c7610ed203d406e82310afd022e0458005019a34cc06886df0dc613c425480fb0c0614dc02880450386172c0e985930932414a0e1c0d10a6e04a66ec86c71ba5041616090bc81a3373c96285c30d963762066c005008a1b8406685cb09e6170c70980d10252041430d8f0d05490416094810509e6170c2e5817f008a4dbc0e1821304a9070e709820a835715b474d4129880a03462e185cb14d605fc27980450ec21da43fa876b0eb21b843e1863f0356152c30d80fd1e1a160c2bf8051012a086c06e82552a0e426ca9940cd800a03443e184f5019903460688404819b1da43fa86df0eb21b8c3f084a91f86198c06640d1800a034427887f50fc214dc2ec81770dbe1b8c254810515a6011437085931d36136402881c3139e44049698129257a0e7465a40d1808a1fd43f080d109e214dc23b85d902ee136402889cf22024af4afc44d99a9a1b1c6a844d3911e486223bc0d109e2384c29b86e10aa23a6c02285cb0f860a92237cd2f262634b2152c17f020a1fa43b487f50fc2084c12a939f04c6452c429820b26dd098e370805100aa35246aa8d511a761c24271421382fe1214880848305020a92105c9d7049a48620e1c7e90fea014488082550436084c30840d18aa2034420281ab89e618fc3ac85c30b9629ac3b4854b01fa05fc02287e90ec2098c39f888f1f96014c02884d31aa503463f487f50dbe1b8c3f080d10952101431f8855246617cc7e140d189ea1012066c1bd0a95022e00280cd01160342094c7e90ec21fd412a820b042e08748a181aa8117001405f808b0be604a20d5c60d110d04a637085511d3604a423780bf0fea1b7c37187e10356176433181af0cb6071425495e3042e070c35442818fd21d8423e889083871b842a88e9b0fea1fa43068113017e01140a98d4083571b842a88e9b025211bc02287690dbe1d6437184f30b8612a42a581ab0fea1fdc2a887690c8e11dc08f87590a9603f436f86e50dc6142c87d81c30066482426c82810d5913663f487f7043a37a2140c17f0fd21fdc12a8de90dca01bc36f828108f6110c6f285b11465098e3fa87590dbe1b8c27984a90ed2170c2a581ab0fee191c23b811f01fa05fc02287e90dca142c019806f00aa098c1b6825508fa344a1b6c17f043a1a8c9b942638ec21dac356824d26021362045c005008a1fa43b487f50fc214dc08282630bb205fc0458e39273e06b412a95db08fa121468982a586da0362045c7f50a6e1f842ec808b09e215440bf86e11d361fa4152866909a618449f58624854b1fd429b87e10bb2022c27881050aa205fc30186e11d361504390825503ba0a940ec821112310a9603786df0dca0a94140841504fd0a963fa87e10bb204140bf825500aa1fa43fb88d5054a376c49f821d072924fe0248d930bee39cc6b98e8d01d2136c10748d5820a05fc12a81dd11aa087448ccd93262635ca46ac7f70fc21fa40d687610ed60f8c46a87930f86214c48bc891243123563f094991c551c8602a87e90fee11f41ca436d80de1fdc36f87590dca1f8443f836d0502379444d8a5c8b63031c50345418fea1f842ec817f017e01143f487f70fde36dc880820b89320952045c4f1020a05fc3018537008a014c045820b22020952045c0530dbe1b8c25485190dc2154474d80bf008a1da43fa87f70c8e350423b85f7272a232446988f30b6203a4045855108ee02fc0298d41021205fc3f0862527d61cfc06c854103ba085480786791b5e3954216818a8bef347c2ad8d268a83263412a4477842e2462131c0050c0602fc022924d000a) (ReplayFast.packedGroup 6 0x1f842cb82211a760ac4043816f0b0e34b2110c00509161bac110934e835715440758d49000a1f0c6aa86eb047a1fa43fa86df0dc21b9469781ab00e213dc6a6860d0bce334438482411a762d1c4e88499046506ae0758d2f000a122c3e18d550dd6017c0d58d4d0bce12c4110c96d12c2126a0d5c0eb000a017407381891a764d3c3848971123648aa0c4c0550249018602d805f00c10546073805700c613ac093856902a203ac00684eb024e15a46a991790d7a35320a8c03f0fd21fd43058125a29657e2068c56d024d003600687e10372001424b805125661fd42ee408b800a125c65987091bc50036028803f012a43b406787c30dca1b7c8f1805901ce1fa43fb808b01a23bdc07082ff0622276c0c48127024a4b2c006946b1bf64e646f54125821200143b487f50fee1b846bb811f1afa35fc6c4915d03960964245828d175e191c0928914824f1b8437193b0801b00140c486eb012a039c06880e11dee014401f90ed019e1fa43fa87f70dbe1b843f080af25960544324946b00c603640068d731abe06ac6b5400d812a3bdc3f480e701c251ac06c87f70fc21fd432480050dd60774028803f21da042406786df0dc200341ad81271c82380471981ab947a1c246714127800a1bac028803f012a43b4084805b00be039c17b80bd0a32438424e8004801b016c02e86df024e236c47088f3121e4cac1388d9f1c22003451e818c8313025407380d101c20c4477b808b0f861fa46cb8e59259651ac9cc8e8c81a3022c028803f012a43b408487c30dca1b7c8f180e70fd21d842a885710ada03440c48d97041e225c9cc8e5883131b9436f91e30f860254028803f21da042404585510ae215b406880e7035607940c441ab819e00143f487610ed61fdc3708d9f1b3a35dc6d4934f04b2083c3848971112e0f8c6d18baf12360364216828c83131b9436f91e30f860254028803f21da042404585510ae215b406887f70fc21fa43fa8649019e01740738005092e1d840d5820f112e062406c80dd05fe08846f18cb3269e1c2492042218dbe19bc5a6420f84560c4406e41ab800a1fd43fb86df0dc2047c6be915d03961bac9728ce283130254028803f21da15c411e814f046d0496002803d0dbe1b8412c86eb115e062467140d18fee1f843f487f50c92033c02c80e7000a00f43b586df0dc238446fd8daf1b2639cc746825901a2122c3758709269e2d54671896d045622bc1f1818918a503460ee81e301ba0c4472a408b811607740ef81eb242215c46d7408b812a014401f90ed0fea1fdc09e811f0dca1b7c8f181090396022c067805b00be039c00280d101c215442b8856d024a3844704848b0bd601860308142824b042402d814100be23b44b181250d6e39ca092c005091612c49a785eb0f863a32068c6e50dbe478c04a8051007e43b43fa87f7027a047c067805d05fe049447780d11236367c9c88d9c824b042402d814081a30c4417f81c9019e1b9436f91e300ba23bc4a9891b024a03446f593911c09049670093911bcd034623083c70865022e067805b00ba039c6fc8e0f1b5a09640ef808b01c20bfca258140811704f402d805f000a15442b8856d0bc639c40a1848b00c323b44b184b0806f001424b87f50fc204cc2ee400580c2001401b85c30b9629ac28c808b01a2083c69280ef035639c411081251b5906ae00280370b86018469287590b9629ac3b4854b0a3213cc3708e9b03564b0c8bc85511aa23a246c88201242508860458005006e170c030820f1a4a03bc3ac85cb14d61da42a587c31d1603440b180390a32136c1108d51272a233446588df1f82479c91f82ad1c1e36441bf8e248443001401b85c30eb2172c535876900c2152c3e1820f1d163494068808b008a014406793211c1e48d46c8420f8d9e022a095c0ef024b4d748e6938081a3001401b85c30b96022c3678d7080c3001401b85c30b96022c301822101a206dc0028603006e170c0458125070e1b343608d511b5a3a249ae92c311b657144698060824b022c0b180d1036e03fc0028603006e170c27985cb008a1fd43fb8051012a033c8768109023e05d48bc808708ee571415082bf024a48a426b84db1d0104960458163000a00dc0288045012a43b4084812511c6250ca9a86e50dbe478c30180f3048a37cc1ac8e1e81a303fc37286df23c60014301803709e6011415280d12a6a452c3b4876100ae160c02a804700a6022c0e18163000a00dc2e587e10fee0dc42e186e12b8a04ac6f98e371a96362c1ad81e723b629642578a508257001401b85c301161b3426b8df91b22383c151820e81a3022c1528163000a00dc2e586e50dbe478c06885c31bca04ac47088e3128609141c386cd0d8237e47128e8905524b0c738804f09ae230a1c3c08b000a00dc30185c30d9e39ea122c0050c06022c02e80f3048a0e6c70f42b99c3e11a471b42a5800a00dc2e586030b86022c110cd710d9a35b201bc005006e14dc960808a842711dc1bf92d88417041c85540bf9a224bc468b40af80a60ae2030c1e1271900de0458005006e180c9664037806e1b8c00286df09ea12a43b487590f86152a01bc08b000a01143f487f50fee1b843f082a509e2180c2ec81390be6014c05f803701ce03bc0438d070356033c15e838d2ba24d5c9ee8606806f001402282a50c061fd43f084f10bb2)) (q (ReplayFast.packedGroup 6 0x143f487f50956122c00a8d090216016433485eb0c2202fc084810d1a0e08042ad8060821b17ac002848b00b6017c07390530aa212c44b988f10289042605f85eb0cd2001424587e90fea1fdc3f08d0d0c9207dc030866d168902fe2f58669000a122c255800d1a1e1fa43b081dd00c217dc6838219112e19e406c4059802a342c0068d0f1a4e0164683821b017e05f4afc40bf9a12042c0068d0f00ba039c12a845d090a120c3918d171bca491a02cc015000a342c24b87f50fc201642ee800d1a1e03b46908d0900b606bc0e38d0d1a321ee48ed834d06b64c0c688405981da34843e18d2b001a343c684810b000a122c02d805f092e1fd43f085e90bba192c0d78d0d0f72024c91f88e511b623844798965031a126c374852c802b342c02f805d01ce001424b8769008200542f085eb0bce349c69180591a0e03b469084f7073e1f0c0c4883f1a56171c68a8709264e15449a790d30e4d01662f0800d1a1e05dc07387690fea032410d81c104aa191c14086aa802b0054690800d1a1e07043658d24802b003468780050916342c02d805f002a341c3e18d2b0352343408787b9028623a44b095f9072e02fc375849a802b003468780050916342c07380c91a1a043c00a80610aa2070400284970ed21fd43ac87e10a9a4d942ea4015819234340288177008207740fa81f71a36349c2b882550382038c22195db0d59003602f80e7000a03bc075800d25ee341c3e180cf1a5634540688d1f09161c2400a8d0b021a343408781df00b2042425a920525b904260688d1f000a125c3b485eb0bce349c691857109ee171c9934059801a03bc00a8d0b00be4bdc0758d07019e34543e18d2b01a2347c384810d1a1a077c02c8005091601440738d090212179c69184f70249043600280d11a3e122c06493d71a12349c0f585eb02134b6c4ec401581de003497b87c31a5603ac68380cf1a2a034468f870900b20144990801480b3001436f86e10086042456d4015801a03bc0758d07019e345497b87c31a56034468f870900a200143f487f50ed61fdc36f86e11a1a0054020816f00b234641f08baf078e346c188822b26ae4f743038d2711fe079415b8b5502131bac6884059802a0104057800d01de03ac68380cf1a2a4bdc3e18d2b01a2347c38480050dbe1b841788d110dd60164115847516aa08fc64440599a1a1fa43b0876b0fee1b7c3708d1b07c6078c5d78b55045a035c44b857b17b90056077800d1a1a03ac68380cf1a2a4bdc3e18d2b01a2347c384805101ce001436f86e102120bc468886eb002a2b6c10790ed1a36078c0a78b54802b003407780eb1a0e033c68a8d1104b2001497b87c31a561bac684810d01a2347c384848b00b2017c01e86df0dc202240968d1b03c600544588b5512e623e4116934f096a063433f8d26825b00143e18d2b1a221bac68487f70dbe1f84188822b27ba0dec6938d1706de07941ac8b14821308f40e8400d81e6016c0738005092e1dac3fb86df0dc21b943f0803f23c600340e1881b1be6014404a80cf1c6e43b4705810902a21bac7408221044a36ac1f0812d015e083c0d583711ada3934471835b08c20f1c0f1894316224cd41168e1f245a3a12112c6e50dbe478c6f98005092e1da43ac92b31ada4c3416f9565017904b6079800d000a1b9436f91e31be605443758e81057e070c028803f012a43b407387f50fee047c09681cb010e13ec96640cd857e025401f87e90fea1b84371831101ba03341189389214605ec305422181e6003400286e50dbe478c6f981c3019e382c12c8051007e02548768109092e206c02d805d01ce242c48788e1035649146c541ab9c6e00fc112415181e61b9436f91e3001a37cc0e180cf1c160964028803f012a43b40848005092e206c71b805b0ed61fdc0a883db0356242c48788e10442362c112c0af11b235b2110c05b00ba039c92241ab84b2017407386df0fc24cac13782df07f20fb405e900118a905460a882bd01e61b9436f91e3001a37cc0e180cf1c160964028803f012a43b4084805b00ba039c3fa87f70622083c23c8b6d044a03740668d8b023e0b7c0ee8231217a09bc73e84ed121639dc47385e50285054600680f30386033c7058005092e206c71b86e50dbe478c6f9805b00ba387c15c83552656243449e839a801b1b9436f91e301d600143f486e10fc21f0c0068d551a721bac0a88d49035608846a6824500aa27446a18271045e0dfc69888571a7a09040f18847197e2d5c257815519a509c66a18d4d1a9208f400287e90fea1b7c697860d0bce0bbc0f48d2d168e4acc119424581d600341108d4d02a2352400287c31aaa1b9436f91e31a721bac3f486e10fc234ec384824510a233ca122c7c310823552120cd4d1aaa1fa436f86e10fc2215c69e884719e50886075800d02a2352400287c31aaa1b9436f91e31a721bac01f80e70dc213dc11081891a761c2456e8124844313dc00280eb001a05446a4848b0f86355437286df23c634e4375803f00be039c0298175010e0ac469d87090442259c24d422184b2017499841ab800a03ac00681511a92122c3e18d550dca1b7c8f18d390dd600fc02f80e70aa206ac029822109ee05d4043849b0562257c69d896b269d088601f800d0dca1b7c8f180eb1a7205440d580530aa2352400287c31aaa017c07384970fea) (q (ReplayFast.packedGroup 6 0x6c00e803f114a2a2a01fc8a9003b006c1458af300ee22ac548401b80ee0a2c01f801d008a0efc0398afb147e2b84548893900361e2451588bb089629b203ad26904d626d2039c077051601d40398a2927d651f400d82890f12106c12a892880f326bc396883112720de44294077851600fc03a8073008a01dc03c849d09020efc00d87870f1252842568afb145e2654552885f058a11a43cd880f25062bba256c03f003a5284521449d807e528452f4481a94200fc14595c6854b20dcaae428b9d5a104c20c801d291106ae3d080c7143d0516405865f2931010e4049196807f228c01f40418ef606aa01fc89b028a2a4401f801b0ebe010453682a5236101060a2889b008a010401f9329158619d4413801b0f1228ac0218ae1003a28fc3cf8a91085a222454387fd14b505169d78145254a29d20a2c145275e2a0c2408a210ef6007451b82c50db61e143cf88610082011444f8a8b2a6e192c145932914fe29ec28090db135112069d7889f210e2a2a237c7a30e5a26bca29928f05d61c4c2b18531293911a61fc877d0db609ac237906b090245ec4f586ed08d226b2240c51d0a522a543aa446f87f21df44d589b312d243dc49389e905ce14848bd44698a3e0b9a221c7a328a510ce0aa838a87371e447f94387900a41a200ec01d29e6226c00e88a306462a421b8c82d06db1cb4428415186760542177c68120d10a9620684011521089616a91c90686446c14e883b27e2177a01fc89f11362bca00ec9dd0f52007440e881514be2bec1778225154a00fc3288ad6844b0364152864f15ad00764ee801d044a2a94ae380750082011403c86610bae498c2ee422593ba089457d801d00ea0104022807906da169431286650bad0db602080450cca1772112c9dd007e2b5c00e865105de297c11283a32b790bbe4ee801d00862b94713917b13d60f048d5871b1d3a5802021c043008a206415cc7830e090a9632b94d9214900fe4ee828b007e2bea145c5a70082011440a828a807f277400e88a515ed00760208045101e26e44ee8ad7008a01049948ac7003a2a9482788b713da26641e089970c9a26dc52f88310b46218c40780d91c4e0efc37a917b15ca2bbc57d8809235650dc43387850e360cdc43b91fd10a100764ee89b714be2b5c022804126522b1c335803f003a010c03c907315ca389ca3c86f504d62adc26486a71ff62bba146c6db196d0a2e32c85dc84e345343a9957a84b31df4836424583f607cc7a742419dea07dc763423f9f1e0d6c7d3422f9ede47547a1422d830e4abc317422594be0cec8d342218f6646ea107c77f22a1070e407885083571b6c87b891f154106368d583ed0959062641e881d067650ea0a8c3a32b010516409878a8263015402887710eca0c6a096c4e92a19049e07d84eb0ada4cbc265412582122f342108bc2821310bc2148bb2819b077c0ae92e2817f29a412340638b7617343fd4011801a001424b87f50fc200440318d79038a06f42ee40938ad2049a031c011001a039c00284970ed21dac3fb86df0eb21b943f080bf037a06c40e581c91b32376443f8dbf07c2478c0318dcf0a8a03b42918d331276311465483c7185203346e14063801a004405f81bd0dca1b7c8f181b11b3207246df87590fc2072c43f8dd9000a125c3e18c29021234cc8b7809300c621cc6cc916f0dbe1b843728b5919ea08cc4e88dfe80c7003402d8063024e15a42f092211bb9042637286df23c6001424b81bd0f8630a43fb81b10ed607241f08dbf0eb21f840e5887f0dc2033c00a80d11bfe04c45d78c2307de33d205fc011000a125c3fa87e10516004400687f50fee047c00a80bf1b3245bc00693131ab102fe3fa8011000a125c3f081c50bb9018600284970fea1f842ed4015807e1b9437184808023018400a80e9001a001424b87f50fc200440678c3d1a650046afc81090f86018402c8063001a016c02f805d01ce001405f81251ba636e46ff8dcb0916179c25a938b12e2004499841258f861fa43fb875902fa12148f68ad322820e5440b8457243102feafc801501d2003407387e90fee35e405f8d2e821b11f460b40598fd21fd402c860c80c30184084c01501e203a46a580cf001a373c07387e90fee57e405fc48516de0e52030c06109ee005407480e70dc21b8c3e180bf00ae018c96184cb01a2354c6aa95f902fe039c00287610dbe0af4242914b04aa010ca5a8d390dd62b2c337947501b102fe0bf84f7021257e415e848504aa077405f8055019e42f423740bf8f8602fc6aa8d490e1234ea084c7c309ee042408695f88213001436f86e1019e06246aa8043021104363e184f702fe121412a87e90ec21b8405f8d55021a2a2445180d906da223a086c0050dbe1b848a58da102132b6c3758d38817f05fc242930f04a9018627b801501d200340738005092e1b7c3708d3300a203443e180cf1bfe57e48a5804318522b6a02cc4eb25a9005600a8d1f00ae342c0068d0f00b6001424b87f50dc21b8c3f08059008207040d48d251a1a175409992c309da43b469384cd011218a40fb94f480b31fd400284970fc2005468f80591a4e4b0c2ed4059802a347c685805b0fd21fd437086e30cd201642f0860b09da132c7a280d91a12042c91f88db11ce19f40a14059800a125c3f487f50fee1fbc37087e1092613b42ed40159a16) (ReplayFast.packedGroup 6 0x11be21f8155107a2bc487287f90c2213044a9824d2b05094606a8251047504be03d866f025e22a4681424f84ee3a92097c54700f619ac3378cdb0ce22d742268baf02aa20f43368cc515e20bfc127812f0f4e4a2c37e8cf708de106461588bb174511be19d83a9082e11bc1c8412f80f619bc097446f86d60abe1579446849f202c097c8ab1a0101ee2a3812f0cde19b433491110ce22d0c03d8c7505fe093c41d873b08de22ac664424f80f631d44548cca80f72ae441d82ff087e01ec39d88de825f151c33786710cd619a414b80d9098e2d2c09784c3097a20ec3d687190a22219c04381490e5e550421f824f2b06254a397c0d905fe131c5a5812f097a1cba433c59925a11fc69ad80bc852f0a5c39894928e5f31fc45488ab19c2337c237c8670f0a54dc945846f252116be0c889c68a2304bc3d6875d0ac614443e24577aa82237a288c83b0f5a1c64097857701b2131c25e872d19be144446f85af19bd14464b785ae825f0364263883b0f5a1c64a2c959727ca565415a85110e5a1cac3978cdf19ae51bc650864d0a02259c28688d912a604bca0487f112c104be0a78599010e04bca464967a8de32843bc88010e3656542c4857f01aa162c0438979092e12544a987f1aa8216be4558c7e8a231eb4aca959710761c6446444c790761eb438c9105098e46b414d81530fe216bc28891030b12027c3db4153a35a441415a829b098e20ec3d6871912ce181ca78815302ea236447f85888a8f19b4338866f0cd619a44e8883b13b21eb438c854717b62c3c88284c702aa0a6caca85af0c21151e3d68e9d20aa0a7488d8b4b08a6036c2a387c30b09276633686710cde44445a18ab917aa114c0aa9055053a1ebc8e184c512a6035ca5f49d197c6336c5788b5d052633124e7c505253603e478685828947218ca934135894604d401949b9817650cc87d49b78e661f124dacd8310ad26ce34c8f7092fb25f41fa83eb17d925f661983ef17f119fe08781f50315056e470815a841720a425787990cfe140c2d1897d0ab9006e00d820a8933006c24c40af803602ba47fc01b11fd085600d82149347006c5bb499b803629524cac01b2bb51cfe00d873e930f006c9f4498580364e3a4b9c01b13cd25c600d959892db006c8754967803647724b2c01b2aa90a4e00d82928dfb006c37e49638036547213dc01b04f5258600d90d092bf006c8c44955803643c24a9c01b243d253e00d94009287006ca0145b5803616d24a0c01b1b1924fe00d94409277006ca2f49298036505a48dc01b2835246600d9404922b006c9e649118036452a487c01b2555029600d80a49217006c98849078036445239cc01b0e7116be00d85ae8f1f006c3c748fb803634d2479c01b1b6d23c600d8d40864f006c19348ef8036253a476c01b20b1239600d8e3491bf006c88048db8036416a46cc01b220d235600d90ee9193006c88648c3803643b245ec01b143122d600d90aa9163006c8514033803600ca043c01b010d22be3f68854912f01b412a48878fea53f40024857900a3eaa423c86929350d2600d87f306960d2416791889037052c11d4813803613dc5b947fd82be0502348c5050d21161e0be8586819b043c066401d867200723dcc3ef2b3d1d2e413874a8f2310ac47d45f1903217c23b7c863289919263b78648821310c4084435d87da0d723c5c47f2c0d1d563bf89068ea7014c94942a3854624422a3c7b52ac1056e0ad85468af705f42bd4225888e08923a6c2a327211cee3d194d68e271a648c343a7903a0e9a382c81d22611bfe40e873a8ddf2074935436b903a0daa374c69529f11b1643193f88d231e9ca6d468b88561d32330c227299918b6431862c8c931d7c85d4633807a49c22dcc7e30b7118be32e93fe8c53006c27d82bf16f90fde1fb942d16610fde31483eb07ee2c02314cb1b07e22c0a30fc01b101e517cadf8193236a562c8864119872a0e3408c940a8c1f226c56a460383c23b42300c5a50c3612722fbc05700a620bc30d85f38b4a18322f5c7570eba160a2f2c1ed03d23b4a2f1c6c51fb116c636786cb1fb10acea6885930f0e14143d386e30dc21fa40029389092e15fc2c1947925360acc98483111a26197435545918036534415f85930f4e14144ac857f277203e427790a30fc21fd43f4958f0c3e264c305458da9a20afc2c987870f4e1414a18854501fe125c00290e922420cd22bec57d0af21dca1b7c81d06dd161e97482548af7121460b454182e6180491b45378036487c307451f8676147a298c79d0cf2168c28188b50bda1b142ae40df99aa038c06f859f013e1ea49df45218cf219b45a9451f907a46ca0a1c1df0285126e24584d509351476575929889cf20c442b44738b4a20bc23944d9907a181c30681550d59135e25791f88997006c3f5885127660b0488944b18716468c1c744ad8d161a445a2449d901e176204ec09d13a91206417880f2b7111a61f682c704d61dec4f586ed05c50636163818c86f303ec917428ba23a423431941518036021c8a582bf10a501de00d8107014a452c42940738f061ccc37f40458036014c69b403f8f0e1e8c2cd872f0f89006e00d815100e6011401f8a8a80e726dc00d403f914a00fa022c8a9007f0a2c00d8151136e2a444558af2803b201c1f794e48037006c03b8a4b051622a452d401b80ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c4108c4700f60ce43a187452a252086403834d0efa208403d88a5232a31722d7c0b305a216ba430c8a5195920b6673873b19d520866438c432a4a19ac834470d844a199464d870d20be30c2386c5770cca089432d8cf10cc632bc827899706a2317c1b68a470b6e16f42d087e306720a3467e91951a0a200c410873b1a050d4611286630cca1c341a88caf154e241c8c287d1915231b2386c2250cca196c6788ad9120e46143e94351844a1fac3fc866506a22bf46f484352bf90d462bb904f132e2664376866b231a0db4112865b0cca291c2de85a50b7e1fe42d089070e1a2fa43e88c31230a326c90c861f16c61aac1218351077e33f21a8c28d07e62ea4848840b035e3ef41a88f228c3f112430f47d18cca16fc82f840720ca4862386c9070aee413c45b89ed044a16dc3f587e30cca192c45287d10e1a08942db881f9152467c8ca8c068fa322943be880722f621d445483e5236232645c7885510a21e241d9832f24a915de11286650b6e16942bb407b900e0ce41f7887513d218b462786dd00f51f1e4528cde86db08942db85a50cca0db42bbcce1114a337c454919518fd0db62bb87c7044a198c332865b10460db46778cad1a0a19ac834921907f20fbc5d383ff18b90db641482250b6e1fac3f186650fa20db468147d1844a16dc3f587e30fa11f4e4548c868fa3465442888290e5a22a464a4577844a16dc2d286650aee33846188823233e34122bbc5a50b6e08943f588a5115215dc60d8cdf22fe31fa2bbc2250b6e1fac3f18665105215dc386d21920be30ba2bbc851233e1cb46154225913619942db8225233e417c90c42258cca16dc44f88a3044a30b48ca8c04844b19942d2889f0aee1f4c11245779422209c4168cdc844b199433187e30b421fac2d285bd0b6e196c44f87f90e92228c3e8881f10c233b457a8cf91fce42144cc88b70e361cd43958883044a33fc386841d050e15dc08c48618b6e465240fc8a324320efc64647d38cca198c3f185a10fd616942db865b113e1fe43a488a30fa21b6c40487d3243231f464288511fce42cc38d8999116e0ce41e08225188246ac20e91bd17191f4e40486db0cb619942d287490b6e16848ca8ced19ba2bd47f390b3116e0ce41128c5b083a241cac447d199564654635479786720a323a4c6750cde333239dc72b210911be14e846e8e5f02340c5454781de0332298c7850f4a1f12085c10b262d12fe1f092490fee0d2c4af41538b5a1a4c0a944bd86760daa086c21d021911be3d693e50986036c229831b05ae0b4c4a98033029e50fa181c42d23ad04be01f898f181612bc298403f913600fc25e89fb097e11bc2a3845d0dea04bc5e994ed060504be11284bd007e12fc23785470cde04bc37a8bc1086a110c255872d0aa253444338bcf104e168c326904f2072265c2b4898b20661b442f6461189d615b49e1454788de00fc25f84bd0dea228c5e5446f88de12fe01f84bd0cde27ec128879f1112207c41388a312ce184450843039062259a097c03f126212fc3cf82c9025e26bc1438302897f00fc25e846f0dea228c4bf8bca88df12f433789fb04a22f844518796825f00fc25e866f13f609444a6879f1112228c3e98c932a1e46841d783e50a222d6a01fc4bd0cde27ec44f8251129a226c67f86e1025e337423788890fa61cbc62d803f198e151c8d084c70d422d7a01fc66f13f6227c25e889b0e5e316c440825119fe04bc237921911121f4466e8503007e32ac25f94f719f226644629501174a0c745f2403f8cde27ec44f84bd11361cbc62d888104a233fc097846f243222243e9894d20be30b49348ba5063a10445f291a1007d1cbe25e88810cde27ec44f889b04a233fc0979219052e337441c873b15ea0894313844d086a1cbc2a886ad2072193436386cb0d9e32ac81b90351f9205fc2ce80868e5f12f433789fb113e226c097888104a233fc90c894d13621d22237c79f0f3a11ba097c66f13f6227c25e889b1102209c444879f025e486225ec225113e253439788a309791cbe11294d4897b1e1443b881d10fa54e42068419097a30fa112c6650cde27ec44f82510e5e089444d8cfe844b19bc4fd889f0e5e25344408861104e53b4444879f113648645f28cc7044a0c7482f8c5b174a49a461648618cde27ec44f872f129a26c4440889b243233744b78cf90c961d24a7787d106562664430812e92df548425f48618a062184ab58ba507fe316ca80866319551d2666e85a5198e11bca4a91ad02a61e7c67c871b0d4222245af87d32342316c1ff905f174a46ac616472f8e5e1d24416c82d1146226c4b3c72d101e120442983af18f91d26397864b0cde27ec41385a311121d244d489971316259a4b0c82d08861cb44b04967905a110c396880f12c312ac42886130bd9219e5e98a3517b11cbe33789fb04a21cbc41388890f3e228c44d8be10f2f0c8c649472f913619bc4fd825119b2228c308d19d1925151e2378cfe8a230934288403f84a233fc57a8b5f007e093421f8487075a237a288c43f090d12f66019269171511be66e8be52236331a128c7972b3904be1918be480f719a403d90fd0cd201ec41b866d0ce23d14aa18b3e80f719b4338866f0cd619a403d8cdb15e22d746628155025e325421f825108de0eac1d683af010e340425d927d09f613dc45291191a05) (ReplayFast.packedGroup 6 0x87e10f954e85772bec2c24009909e0022065c2bb01952f463d3946e80ef13dc03b4bcf8aa23b9a362c7a10d891e3e3fc878e84e319c4138426380ae098a5d1c80723a516d643585b494d73d747c181f720711d0e3a181e503e236923a1ce5703c636c2290c1eb03de3b42092c1250e8629aa092c7430a4104260928109085610946214ba1907a4d2a2c2c7690ec216125cfc39b08352e763a48cf0856b0e2c15a898c97371aac357850f26f92e6640c92568a4f149c8258ebb0a4a40fa293c5271d6a148c75b45278a4e14a481e4b97a54e439c1c64b9581e603ac7894b938326067c3554b8987f20fb4622440388064df25c2c9df24012dfe5bf8c72925b24b48204b7f98960f9c60a49d58ad6275405e4b7d8fca0e42496c55b1e210c164968304922b245490e46fb84fa1bec3b94b7b93be2b5c6024b4585a62d125bbc1b7090d2dce20881da96df14248b64aff96322bfc1f88b1096d71f843fb87f511e5185e8b7861696bb0ee41b5480b901646da5abcaa30c9a2b525aacb930c9a2e6a569cad318d5223644687728d17168c3454b5386223cb20a8c0ff02a12cd6038806d0c49290e90881d2924b2fe46338c33124a2e121b2c81d06ca214a1a9c353148607840ef8ecc954b0aec87349e7954a2cdc3278b348c0703dca38451b81f20542116c5a3045909a628d89e70c0609a25a8c1e903da3b225a6cf4d03fe3bca5a5c5a718b12d1e04b80bc968b0b741a28f9e967f1d643b4854494671d643b4854c91ab23545198ac294b34a840d08a58823f1fdc3fa811e962b245485c4b0f84ea00ca583c217182d292e0258a4a8a37279c79d42f985f2146a4ecc2bf13b12c060c092e70c492bee96186f895ef1d643b582fc95e70bb417d877295df13b42674ae581420392570c01926b2069a56dc8d90b052b5e4ef83e707da2e32569c64d19092b3e606864f18112b2e58083ef16092b1e5d283ef16fd2b0e01988c909292ade3278653194525164a28c72847f08fc78c8f1b06aa3c72557c1d305ee07521c4c16907112a2e0148aae9497013c54540078a52001a017c02b005d221e3f08886845f292c1174aaf805a069a552c64d0ca62d4208fc11f1185290e76d81e71e6923060f78ec4845f08bc5218ed503fe3cba007c1df03d207ac7c2400983024daa003c009000e00f446088cd0a524d9c00790c2800f23340034a83814600ca4bfc97f05061b943fd406780761bac270806686b30d647d882ab1f1d0d6615482ad1f390d5e02a82b1010d08fe11f835706b23e424b3c6c312cd00e601c92f493b301444ec4a7fa6b202f2525ca43149607b40f48ec491c30e4c470436d90620db23b6ca8314fe3af23adc41520c9152e3ad876d0a951c663d78718952b0cec1b74a9180ae13a40434a8b80923b3a541c1e703da3c5a53fc1e91d8129ee19d919094eb1e1ca9745fd89da17f4536c1750c490eae1d5808694d719c465e45218a422d0a534c86910d61aaa52fc7590ed2152252dc2f3284d25461ab835b1fd114fe29f80bc91c71dcc31e942e87f7510c1e388e312a20fea52cd175006525061a1894094ab1404a1a4a539dd23db40f98f4094973ccc7b781e71db1290e52181f903c607d47634a43845e07840ef8eca848b090412281df03ca3b4a120ca43048a0902521ced51e5e08047bc4a3fa3da09540bf885482cb05949144a3daa72071c945416782ce223a51bc64d231528ce25080328f671ecc4484a2f830e4474846915b20c11bf640686fc9457169430c85da91ff014447f427d84ba09f2514c7e50ff217523b1c7630eda160a37cc7690ec2160a065c6f927924c8a000c04b275a032c00088b2944f0c3c6de4a21822a502a50cc421229a061c8e54a118b4e143c320c65b0c8109160f08244941b00b401382dc940f1ed4a9949e7827a09a40ef81e71dc1276e7c386d71ee9276607c808693a31b5436b8ffc938f1aac35487b127e926c6029805507150ad602a82b5010d12c60aa84b092ff097c141407586720fb403a49798d5608a424349678dae1b5482443dd85c21bac1ee495b905e54ea462c8c50cfa19dc3388cce918b23145a9866b1695231633a866f168922fe417948b10a122263af875724f121f643e90230d863eda43ec6bf0dae3ef243bc6c30d763f12433c67b0cee32e2339c867168619cc5a548678cfa19e433a8b38905b444486648219f523e4c1ac8f1e903f256c36a86d720611d0e33c866f0cfa2cea386cf3d03ce3b8a2c8c6eb09c222fa18bc31719aa1dca159c5910566538a2decfed200a0d6479445779f7e39bc14744038a26145401943dd88062e841ee889f17390f761ee8b8908062e849f3889b173d100ea508b8907bb53cc4548b9e86db20741d4885286a3175424b80048697112c49c428f86760ea41b741a1869606841ee422588063ab2009c7090e4e26ec4b589130966004c147407b8b6e16f42d086630cca196c523822506da15dc1a8807b0e1a1d0c6578c5f209e265c22e9219077e33f48cf879718611d0e454807a8e1b01ec112865b0cca22a4678407b86a215dc1b682250cb6199452385bd0b421f8c331864b0e1a01ec6538c8718a21df482f8c21100e0fbc19c887513d20a34a1b882c80f71c341a8857706da089432d8665148e16dc2d086630c9601ec4528743180e46546174743914a417c40f8c9880f7)) (q (ReplayFast.packedGroup 6 0x339a675c32327a5339e0078f3d03e23cca424c84b10921fea671c6d10d763f6266dc1f703fa3d0a66cc6d11e91335e3688f7297231eec5c84cd583c6077c7af4cd383c2077c7644ca781fe2bcc3f84b4d969a3e040f08f06969b078c0f68ede95972c4c59883ef1635235e56583ed07f22c7a43dcf0b1ebe079c7e441e983d22d347e3416d8746531425e400382c205b2000d3ad000222cc46b800323dd05b60b68f3e8b0705a40ae8f52812f025c24f45118666160a04bcca710f6139c35581d70d4e025c28881010b2e0eaa668cf7903ea3d3a5c8c7c1065a08a25a3c89b113e33724bcc5970b3242f243dc49f194e25e443d4a91a54e09f49f8497992f2139a2c1c5050f4e29d41988a910b0525e62c986a690f7127c43d8ca709ce2d1c0ed81070d4e25e415e859721792d565c88b54999f03bc0758e94999b1fac2ea4cc5885a3e524bcc09712f2127a661c4f126c533066608cc28123169c24e408f8122023c4d64cbd903a48f25a3c101168d177e0af8f4a875b0a642ef43ab875a0eaa653cca72a8e3f2c357859309cd329e43d80970666329c9be81d70a2a02f2653c09706620ccc43d891b0272021c0ca84e70b2e1abc24f487b865a025e04b83518fc21fd41a846cd8daa3a0a10cc2190d991e5e33a95d68bcf3d347e885e71fb51ace4328796812f21ec04b458d963e0f9c58c44e78d66505224fc58d09cd0eee40790f2820b0ef41dd4097820a139c08294152432127c04b85e3194e06540eb81d5267204040bc86470e7e4e82653c6af0b2e166447746cd994e1b3435e86c1208d329e7ed8fe10d723f5a5ced40704d112fe39f8850820b025c4b68104843312fc10c4105820a1632358c59d0b36021a082ccc10d66127c04b8b9d0d6206540eb81d52672040432387e30fd648642f188510e7a0412358ccc10d661abc1fb85930b2e16642b488fb2432090c66086b30bc6110c0828179116a1ac25ced25d17092e4e041922293ef09742c8c2b72305139e4fb86bb0d863f6a24fc0971726143c24f809709ce4862155c2ab0b212e4e04b849f032a075c0ea80b70c8e48643f587e327662144194873d21792c3e16680328d9b412c369904c893f025c2d3849f205a48643b28789093a203c2ea8139182213c495c449f812e48642d3880f0baa1b2424e886b0d5e18f465982cd0272243c24f8c108d93169c321cb9b0c85139e2d3849d10d604e40ca81d726fa02dc27346b38d961b3c3638fd48d631b1c7e7887311463e8c68144e78eca1e24407873f063e36f4358923709cd1ac6119837d09cd178e3e188588b57203c8ab458d8d6a2c3a10cc2190bc63f722b7c86b224d12fe35886b70d663f5210cc6c90d9a412204bc58d0b56025c43684bf282a27dc35586a70ade08642cb85991726075c114875f0f060f849f18a28897f443c462422982021fc210cc86d059e1e2410c84bf045245122c6c5ab012e163441686a713ef413436a8fe08b57330443989f715a616ac04b858d0d4e2c3e36386cf1fb927de523864d0b56025c4518caf0b1a1a9c363846d1fb9025e65e80971c06317a3a4d04f116e00fa04bccbd012e27dc66145ab8e9216ac67049f793ee3214523c8a319e127de52389f7193631f441385a3243250548cf8c0506722e746ea904f161d2e764cb828d191a20c45594b0f98e6164c63549f787ce4864451919f1861025e65e8097194e228c62f4097998232f44fb83e7114624bc04b8c308b5719ac5ce4097a2c604ec83f87f90b5616a40ed921d012e2c3a4fbc9f719831b1c3678fb893ef321463e8c9b0cea2b4c52392190b46209c9338c8d13ee2dee09d906493ef2dec602831f06722f2c14689f7060532f665e88a91136310a65eccbd1982330e81286d51f75330644d9525233e486265ec64f11361f4a65ccc4b0b1e311265bcef503fe3d3a65ac0fb2a2932ce3c4910880cf001403386331be130ae3d3859318550c4e36183128a47001429485231a4118fe3b087590c7e1f12632c005092e02ec51940df81f6037a629cf6928a23e3229fc1010a7d2a0e6298a8311562d7a569cad30c9e194c6324a8398a62cc2017ca8b005e04545414ca98f0e142c3c74ca79882193c61c41e9994e07a40f38f08994f3d740f68ed099472f442b58c998f4e162264ac4f72789316600284e109aa39d2095c0051a4e37746b98daf1cfa14940954c558fd21d84188889098a72294aaf4c519cf61b5c6ec4c498d2a4faa233c4671f9130ae9db85829847014402b858098430a6c0194c139146304a60dc321064a021a609c89b15250cfe19f834105ba257a608c329065e021a604c423084e2c225f7c89b16612fb62178c4097c7107ca874bdd90ae1ddc3b789ea87770eec0434bdba0e20c0a03ac77b00e92b36566933e8a37014428d4bd982fe305a5eac6190c3a4d62189c6bf1fad0c2618483130ee5148694b85211ed2079c78a4bd383f63baa460ce9320ea1454070470d92d612d2122c2451dba079c79b424583c2077c7674241848a090438681eb1181050e0878142928752c44a147438e86377c6cd81fd1b890d262d6908084331fdc1a441198ff2046210ac219042925ce34b8972960f471ca104afb82e22c1a122c1830489219e43194648f2319f443346858d0e463a0a1c15d028512b634284ac8b631ad42d845f18d0e1e422c2c86b0be1) (q (ReplayFast.packedGroup 6 0x1d6415e8005092e1da494d846d26320cd4231c9dd08c511b63ac88d3109e1d8429e87c4870f509c00f899a816f4c0c3ac87e110f20af40c08005092e1fdc36f8af71ba202dc4c2821308da35646df8c29070e36d2236c005007a00342368d631bce345c72243879aca0d6c61340678022001437086e30c3618ccaa98e7525b2019a1b2ce3f000a1b7c7458df907ba3492095c005092e04ac1c38b85070e234c0bd812b0dc21b8c30d955307ca1fa43b487590fc254dc29184f70f86041c2cf80770a36214c1b2847f1932014c0d986690c2e38e4404452382561d64a9b838711a605ec30d87e90ec21f842918853036638e4310851b05761d4c30b8c5113ce3464a3f86a68a47234c09587592a6e0e1c0e4817b09f62764628852303664a4c71c8b570c9e2a6226ac00509aa13747344d4982c605746ab4cb589ee001424b8769264e32d40359292970b07245194387910e04ae0e687e90fc20e1c8b2812a936b26d4379412b870e1fa43f0812b10a52e060ee890882d3058c0b48d60825706ec469861b09f61fa43b087e102564144311865b0a360aeca3f86a88257073c469861b09f61fa43f086230cb6146c15d86a7105a04aa333c1752bf10e1e0dd88d303020f943f487690dbe1f8423b84f70c361994331865b00ee041c15e847f0a36014ca8a86171a8619a44048415066a199c5498a7d150a29dc1c38a808ccf1fa445488a31426199c06c48098dbe2e045268a9314fa2a1453b8a81101241a25c0c7611152228c509947f01b111de46980cf909e1012027c04f019e11da469d2c50fd21f8489b46cd95ee001436f8d78825304a436786cc88a31b5471d40598d52114435340498fd21fbc02c8b6b0ae208c435740018092001401e88b311a600048f249df970a277c5c091fe89c7299452683ef152505862718160809f013c0248d489b171fa43f78055019e0dfc5b54cf5800a125c36f86e11bb236fc6ff8c2910e633d2360ce891cf61b046ec4d799b6a36fc68783dd1bc105866e981611af13626179927e9b0f42fc25e838b1076524255fc709157d093e2c18f2d045d05b60b683a30f06093a675c22719d5093e40e816d097a4e9c1c5883b049d360e6bf8af9914a226c57c4d7f95fa35f644f8af49aef0e8c25e4d758d361a4ca034d7380e201bcac74d1d82ea4da468e457d8f4a1e1c2bc912b0af915e62bc87a7276d1ac619886b09ae3542c3534d6794d2359a26fc3330ece1d7c46f87350f8a13c4842424586a6137c26a82451f9d35b62c18951085610c462f8d6b914a31726b4c8c90bb12b9643590a8911b21b41ec888c8afb1dcc2be8ae49acf1aac89286ae9abf15c48034d5d9136331a52fca5f071d335e1c592a3053d160e2c1889f114a2d8a4edccd713b5257e014801f004e0b444af4d559aa621148054d539086210480445df9e62079c76b411782e2045a27ad16109ea175a2c1cb5f11362d82001c0030b06177c7d64a598d524ef4356492da8f214147868c2a917f1e943d386ac8e331f7438c411782ae00b408b9280899720bc304892d0c16015c45f84ca834729640d18032979b2f2c44d8bcc97cf015c25d83269457169427584f10c0e1f74515495197ce25445f24be7913e22945f4495191362f9a388c7770f711836306812d0ba9153e388854e8da7122c26a934509691ae68fb86b90da524b63ee87e30c15155649685550ab23c3a001c16b0005131e37084c68d7b254479283551e4d1ae635e86b91f6d3536a698ec29a97114449c46d3a0461b4c7de4b479b9a27820a7c14f272523b647694548f8f2d1c3e38ce09a63352c44d8d309a97582461849b78f0626da6a3c8ef124628740434d4380a2015c64c48b5872a0e3c97388b49a83442c3e24d3d8dba1e6c2514c219052208c68047179076516438b84c3184134ee4508cc69a731dfc7904d37901e23248da4d358ffe30be61788071a0917be8cf925b0c2617ba699c82717b51c663f585da88df20ec38c846e9a63227c6164d2f913a226461f4d219a4255c46644d21913a226463844cfa15e133a4e5c76f13952f7636d8bdc8f1b1e346904d2d8a06436c6ea4d2b8b52455a690c4a710324a7a52fd413072924ee22483431276297c4188de88e970ce43a54d1f887e20ec5cb42d585aa53a268ed3870f89151668a854497b710b45ed87508e73129c39c4d1b875e26c2662c30320e2331268cc23906f608d268bc1630555149675185251fdd34563ae87650f89335640e90b90fda214a668c7e30fd6214a5fed5b72a152c466688cd51f912ade66d8f6f04063cba009c2a70025161e56988ab156d11ee23d858694bf203c8da83e386860f8a483c005092e297a1f1c90707c5225e0358896959731f461b83ef17f91636565858d07d60fd458843df87be569a671cb0316620fe4589496792ce345257fcaff1a0e07d47694cd78daa335a4b3c96719c534564b38fdd0d7e3f52688cd112c162ea2688c89f11362e9239bc3e926091cd639b8735010d343612e95ce969b2d347e28b4d1eea07e47784aff83f2341a46bc8d715fd342ea4c92189a13203c61e4cd199aa3342683cf0b1f0a07cc7af4a6b9f1a3da40fa8a6a956f2adc676864d195533de86f90b7264933ce4188cbc96fb20c45be885499cf0cec85c430784c20c1c16e41ed83da078cad241ed9f0a07b47714cd599aa) (ReplayFast.packedGroup 6 0x43a0401b803600e43ac87e10731006e01c8001003601b43f487611b06223c08688908073006c000806f007201b43ac87e110f2205c20983c3263900e600d800100da01c401c86250cc60004035807100c2167c7fb8d8280c30004038863e8073006c0008d7300a2014c3f4876100c206d430b8d831122019c222803880cf1fa43b080010036360c448805100a601840da861708ae2a0a01cc47925a6283a00dc7590fc200e40e68879003600e40e081cd0396024c2e387c300021fa43b0888f00ce05f2049c0390382024a033c367009f0cb490c40398eb21f8401c83990072006c02781c7035e019c3918de50fee42e400087e90ec2223c69840678af6362c10a930f1215013e0e280398eb21f8401c887900ce00e400d89a303a2126400087e90ec21fdc447804f0e4642e46f28d30809f1d843f4888f009e00043ac921908f20c8c3e28d6d02d24bfc6e140398036013c3f4876105e200e4209888f014e03640008005092e1b7c95686c3185100e63c58038814f1d843f4888f01b2000400286df1d1a37ec37592ac80cf006c00087610ed21d6437087e101fe073c0dc8067012614f443c856b00c213dca8a8ca313aa005c30e8617046a237c54140938036013c2024067803606e436f86e523c6073c0278def023e01840ba832910261012027c0010e821f0c9754049a9e6486201cc01b00021d843f484d28037006c02481c1038e06bc0e280390af61c8c57b8de50fee0dbc4d180010eb21f8443c804f050234c2027c7590fc221e42bd8093009e041c3e18005007a2bec12a926113be00440ac92d31bce0aac7224049803601240b080670b8e072c0e681b50f86121c0be930306ce1bfc18e80a711e105f600286df15ee1b3422886d51d0e348c1ee8df682c3012400d87c30fee1d643f080670b8e072c0e681b5134621e40b0836706d61b344ef845082c31d643f0887900021fa43b093190dfe23c490c831f1122029e1188d5e80cf01243ac80010ec257e403085fb1a39012600d87c3012631640278001000a00f43f48761057a05a4024845d08fe11e4a40889100ce4bc40e581b50d9a003489d832312f2376c05381611702093a053c7690ed6029a024c01b020e0124a40806725e2072c57b817c80cf006c0b480608093006c0e681cf0376019c20b804880cf00043f487610092105403389168093362c0b480010fd21fdc3f7945d072a2dac024857118aa08c4803401b841e07040e381af038a00e42bd801b05021d643f088790e4637943fb90b9000234c200dc20f038a07040d780390206006c12a4027804e509a107c40500021d049624169820e05a20bec0012846277490c416989ee2442053c0af27ba029a067c2c123e502dea5086ac80cf0af43f487f50fee1fbc3f0837b16da23ca00dc001010618fa00cc8a12add000600c801b0002001424b87690eb254dc05b854d019e06a471c806702572d5c32786531531019e05b8067019e04ec98c86df00361c2c3b587f7000206a41f0883300321d64a9b8e3f1a4a37e45bc82e11459033e00c8886816f006400081bd110d01de1f8820e80330064331800100ee006c03687e90ed21fdc9b28d43021a37a200cc7590fc2006443c80190ed61fdc00081af07c2006c41981c5120e07040028497016e42e439193191bca293c52e8a1b07e224d205bc0cf00ef000400284970fea1f8461e401b800202dc3f487e1003605fc03b40b78036000431484048117390400286df1d1a349c1ee8dfa80731fa43f7803880cf000400c81bf110d006e3f487e10036215201cc21b042e2daa00dc0010fc2040c3f4817d097d00660e3800180024c743f487e10002214c3e188d309f604ac3ac887900720064443817b1822237c4d189df003500e63fb90b906d605ec6d040198002234c3338018803758146df4019a6061fa43f0800110a61f0c46984fb02561d6443c873f0a36304446f8c1b01ce0aecaee957525de13542e38de51346277c6df8d631c2a379c0b482a90071000600c813b0256234c427808b00324bc40c0847709ee006c3ac87e110f20af4083898519ea011405b815d1bb6000428c80668003234c0c0847700320af4083884f25e213dc00d87e10fd201dc4c2812b01161d6443c8cf526b2011447f95150aa2000419694270d9e0d92000d2f1057a06044c287590fc221e467a8c591bb61b7c00081b115ee0cd4231846c8003004471c861704c600040ae80b78d9e3642045c0190b8e234a00cc3a9110e4c0c15e88d3109e06040958005007a125c3f487690ed61fdc36f87590fc202dc1c3929b130a084c62c808b08ee13dc29e801b00ee23fc00c804526b21b346ed801108da11e41ed865d03a235245c081a6870f02dc98182bd11a6213c0c0812b000a00f424b87e90ec21da436f86e10dc61f8404593290c42554c28d821318b20e1c3668477001a041c00d80772a2a01146ed858908da11e432d89c703ba3524484446d857a0e5c19a8a85149a288c6bd835d10650e1e07f8a7e81170ebc46982bd030204ac9818af701fe26143fb87591ba202dc3f08879109e1fa436f86e10c4205441ab8a851512138c0458e44816f0af4469884f030204ac3f487610fee1d643f0845d08da188428d80b7070e196c0e887c51336041c00d8de9066a114c6bd8ae0816f234c427812b107e02da236c45d0256)))) (q (q (ReplayFast.packedGroup 6 0x1a26341868a8aeb287484988de899b040c51f449391522ffa1ebd28f0f4a00d449c93eb10d215d42668493038a0c24015803107ae0b741978d468d03264c1f0466790be34e220fc81d12820ff48d84305883e0c145f1463f86864242170c82f05c106960d288ec8c671cac52b92a72735185ea2c80570e2d16ae15b8a908947128ca5084a30b564f9c64e889f194116ae64f85ab2942128a138c64f04e116ae44d8ca08947318c2d58c630c2e128a206c40d2515185e33295388ba7203c10745ab9152327a251c8ab1939039689584a301c91656417880f0b1316940df457d8b461a0c517457998b6227c62f456f8746361a2adc89f1785155e5328a9307e2288a2a6c195142d14e671e819918ae0b44587452f8a7214bc0e24547aaee310a2a0c4fb1a2a447a00cc86f003112b67578f7f1eb2151c7de40d99f7e0abc8cd400f9622036400741438d1a12b40a1453f855e0e42256c68d095a1a043448b388a6b1e0c39a87c487eb549462183f517ed128e05081c482530b248d087d70945006600c81288a530b541184143895a050a18cd00706320c5a291c0fb20a5147ea9189988a3b061c84e400180022b9228dc0010af11396000888c89b700044af44d5800224b2269c0011acd133e000857c897f000469b44b58002329a24cc00110910e0e0008382891700046794477800250e2236c0011721118e0008c2a88a300045794229800208a2222c0010add10a60008cb2882f000465e433f80020cfa017c001005d0c260008308880b000429f43e18002492a17cc00105f10f0e00086fa873f0004471431780020c5a1cec001144d0e6600087f0870f00042a0437d8002147a1b3c0010a390bd600082f481bf000406f4365800248da1a8c001108d018e0008062831300040c44313800256c2178c00121050b86000943a85830004a1742bb80024482051c00101450ad600090a68557000485242a980024fca153c0010ba50a860008dbc850700049e0428180021c1213fc00126b5098e0009348849f000499f411d8002047211ac00106f908c60009298843700048d9421580024762109c0010ddd083e00091b4841b00043db41f9800214d20f6c0011491073e0008956838b00043b941bf80021fea0dec8991639068e164901c82fb1e1c94741678ebe1d9c3e2416199fe12bc66e415f8002431c9254159a542068a00cc019165e22745af414399621a3c59d412f86760e42094cb61114e2cca08fcd531aaa40a208cc42917d9044e40388051801040644f8d0280973cb400080f91599003e588804b156e003c79940d983e22ada068c0d101b207f40f882051da9036606881ed1ef207e477a40d181a203645e98f6e81b307940f78ed881a307b47e440c98fca22ba05ac00110961502059cbfd0b0102be73584ce812750c467b408b83062bfa033c7f91285004e331801280c313dc515404b83ca336a023c5a90b5500f635a831280230f14008403b8fd6046201cc2e91a1900de1d782b4803700ec15540178b2a273a00ac1dd179d004e1a0878e80230d3456b400d89b6004a002c829025d00063f087590ed2001424b801b001a005c4438001037e06a40de887f1c72153409540018036000400b8015110e2cd42f08d7300ae3164029801100aa011c002803d092e1b7c3708d911c1e39c474582a709161c2456e84b52b9a25ac97888b302be389200bc015003600e4006817f00021fa43b08759041a1f1427b88df2432059c92f401580360d42006c01b0002001424b86df0dc21b94006806f00aa015c6b980151bb237fc6f08add25be09fc3c98aed0ca6319454e40158d9e00340008061002a178459a4015800235cc02b8c5900a6004402a80470036001401e8d911c1e39c4745815d054e122c384870d1165003600d8005092e003405a80371185003600d86df0dca005438d88870276012c045800d0e421b32006c005001a012c0458d0f0a520004033801b110e005c1cf85e1196a4a4c2a880d1268e372a045c04b002e006c4ca800d002a221c03380050eb21f8435b808b0a52024c693887f192a4a4a045c00d0d6e012c00b80150036221c09d8133132a1c6c03386df0eb21b943f080af10fe268c0eb931916aa2b3c24c80c90506022c5c4933313ce34fc0f38d80815f000400d8887073e17840028cb5252615442b880d1268e39ca025c00100ce006c0068015110e005c1cf85e109ee1b943718133006604ec4ca87590fc24aec0e480b30aa221fc4d18b5501262b3c0258b890d6e36fa049c0010dbe1b84329864d19da024c674404b8fc2006c3ac887f000a4d1c5678b891c664b0c7204017802a1c6c2024015801a00543678de0802b00043a08066801b019c00d8001000a00f424b8dd9001a221c0bd80391d16138400a8519167e28cc27b839f02024acc2f080871b5a0a8400b8d910096057482e8142802f178400d80050bf6005c0578e891ce202549a3855b1aa1005600d8067110e05ec01c8001002a0e7c27b801b00021d843ac87e111be52747fb8d0a802b001400d8067110e00e474584e1092e1b7c3ac86e50dc61f8473d8133027600cc04486c1258639c424588d11a4a072400a80b310fe38fc4d186f91aa20a0c2ab95cd09c9029e53a80f481271c746724067803604a2030c113000235cc02b805500a6006c3708e8b1c1e39c41ce8abe8073) (ReplayFast.packedGroup 6 0x17dc355439f80a2014c1268439032608ca058c5a501610086010801f10b90cae02b805515722bc43d690fe85a319bc33a867d15562aa47488a0a825f0ea409742cd80ae0154165c7a327c90ad652e8a2d06ba2b8a10ec19f2a1106ae336832a82a7155482240fda09e218c28082c529b9039652e83e709c5005607e801513be054c1f38a5d0cb608742c6824301ca1e94ad18b7f056a06ac50b8c0d0d2a0b2c18f8bb0859719ec2d38a5d10ca0b243d080c7143e309c40c8970856b19ec0c182cb1f96303418f82b517610b2e0c1867b14ba1e24435863d00020aa429c8bb1181a0ad68b989012131087607e939d07d103960a980fd11460392104c7a50555054e07e801513be21ac60283390412163410e818302a6143c1548bcb08563e5458b89fd002a10ac07e865b2b4641dc0728acb042f1e7ca2d4153843a054c07e8a9313be085c63587bb0e4108764ef831f041208744ef80fd152600540d58c6b0b1a0b345bf421d81fa30144ef87890f4e0b2a10bc2090b1a005407e8c050672277c15a8b7e8413054c85880fd0cb60f944ef8a93032a1a6c0d58b930d2e4e7419783291026304404b84f1043a085c1dd86f9145222d20a9c1530f4a521c07e89df002a453c635820916fe163418f82cd97960b248b9842b130622e444242b583060ad418f8bca856b45cc215897b20de3e52104d5a302a7277c07e801510d60394104850f0f120fac22284db0f4e0aa41f38339059a2a4c5e582b50b1a19f41658183198a209c4128acb02a6324a165c0fd002a0f9c549850f13be196c47242b58a1e065434d88bc841303f400a820907ce0fa2104c9df01fa005418f8e3101fa277c00a914f04120ad45e594fb01ca2dfc33c879d159653b44fc89332ad24a14646927712890ad62c680fd01ca19f408c89df229e2dfc15a8789041213fc4519219063e4a3c5e58c93018e20944c042b58b1e082607e801518d60f9c1f540e58e4630c200ac0fd17ea310439b80fd1882153400a86951d85005607e8c410e5e16344ef87530eb2312c537886b002a11ac4558c5b0f121e9418f92b9065e2f0407288ef018e3be200ac75301fa08243d289df0f121cbc5c9925f188216342a68243189629bc435846b11563b0c6898c5b0cb6169c4078015073e25c200ac2cb05a22f0411a80148413277c07e87530e5e1634625867b1882090c537886b294a453c0d582b50f7614bc0c18bc123260b0c063820911fa433ca2447598b16453c65c454d905615323a9c0fd0ea6568c62f475381fa380a3a3c0970e8306a4048473791461c8a397c0fd1882380c62f869d27d615364558c5a835719742848795229e1eec47240fd915206ac1f7889b07ea03f434c93eb114a30fa07ec72f12fa1df444d83f503560fbc3d289df0f12217c61a858f0ca6196c39b80fd0d3a153207ecc350f4a277c3c483e50b1a19ec18f8c3510d62ecc07280c71e223c545c98695000203f492f8b9c8e6f30d427f84e313be0b0c3b882cb11ca2ecc0ca900d0f4216348b980c712f6353c831472f91360fd43d289df09c61c82391c3f518be0f9c64d466587ea30c21f5c1ab11520fa60d588a3186106ae6028beb07d206ac1458bff180a1a649f5866483570fac60387a513be0a2c5ff8a4d03562fe4390c539055506ae60281ab0ccb229415241ab97f60fac603828b17fe301442f8beb149a25949f58c010cd21a742c689dd175a0b240d54419846a21521f5c89b18090a2e5f58c0505160fa644d95248517277c602828b083221cc2c68beb17f62294152951107d10a2e3138beb180a277c1f5858d0c9e226c4528c07054a0a2c43487b11fee1e24197882b27d6203c34082c1147e146c13444938cc651da20ccc05113651f460343eb980a226c4528c072a920a921ebcaef207621421e5c787101e4fac41588690d522dbc2c983d708c50a2e15294a105162ffc33288a9183d0a2e325818729420a2cac9899d116e2c5c4f683cb07ca4a2c32581872b26266486787230c96061cac9899d162e22dc4f683cb078a277c24983e9830e564c4ce8b17116e27b41e583eb063e2eb21e5c187105646e420c906107960fa43a387cd10ea124e4ee8bb08833107421087b317590fa6390841910150a2ea5084930c9629445fd83e9051627944b28c0f10ae199460a43e987ca0fa41f58b7110163052391c2c908562212249c6631fee0774a5d84930e461cbc0c3882b0f62224420e8ff70c96199460c8a5d2592267458b914716ea1e2419786cc8e5f199460247238926192c437818710561ec4448841d1ee219a41e287230a021df484e89df07d61e241978a4d0d991c8e4548bf88927199460f8ff703ba52ec249441987ca1064390c3cd2ac60b1c4ee8b648e3b060c8f042a5854a30b43ba8c1c854b21bc69888a90f4a0a9460147178bc2189ca5d40eb81de03ac757930b1e051c360fe81f71ea907666128a3681fb07540ec80fd04a918362d2860c8e0b0ddc30546fb8d524faa37cc7dd19991bbe10e88968dcb3454ab6404d809a41ea371c1d70ba20742347c8e911ce232c47a890301de1a3c86246e182ba47d22b4c56921bd1b7e0a6883d0c3a182a366c80f106200d46a346c38d963d92360c0ef01d23bd2292c5251fe10f6613481e907b22b8207fc0ff1b111ade1e3867e8d1f1cdc397468d8a82259a345c6d71e95)) (q (ReplayFast.packedGroup 6 0x162c0358071069e1464280859f1fee2644a7982b5059b2b145098683135244744d286d904860bd215ac3db0a3201ac038859f1fee162c7b88565056a2af445482cc856b1e0c15a42cd8a0226a44cc89770a56125c1df82cc869f007c2c5806b00e20f64011859f1fee2294251834f153d008e3d5801f0b16164c0118add155a22941058adf0bee2af2011c06d0046129c1df84e31fbe04ec196878c87b310a49528ae3094e0efc1cfc39f15e908f600f823d06560f642098423085353cc55144238f56007c2c592a515da082c89e8ab48827007c03580710826108c7fb88350b3e4a946898af5088214ba211c4a3254a2b12209c5f7101e128c7fa8ac487b3189c00f83d9082617dc25188a914fa4facaa295508827138c086844127790f661ed801f0b160d3e2f0886f0c4e0d3c89e8991297615521a7d3eb0bc21eac313872f0d52082caa283048657162c02b8aa7254a360c57e85930bee110c8ac8ab904162b2211ec6e70db6007c2c5806b00e214643bc859f0aa253cc1f585f7101e048c1ec832b15fa2b242d1866b1052413c85990690a5a447419b80a9134a1b6411e834f106206fa1a7c3e500f6076c09d85bb14c21c2c1a78ffe87b301ac00f80710a32167ca7983eb1ee21594334893900ae110c4c8882b0246203c2fb86e70db604a44548021294229f41ec906908520a242ab43d99152189c036806b00a2014c03780710dde0c145048a7d07b220a485985b7066e06fa010c8a900d6007c03885190b3e3dc42b286691272015c22189911056048c40785f70ef21b6c313858b00da0144029806f10a21ef410694a10dde0c145048a7d07b2168c41490b320d20084296833707ca02a40df85bf03a10fae6c1839f07cf2bd41edd4a109c50e7e45588a505eb528454942cda9422a1215dc43915690ad6434806b00de1e9449c807308820c2417a8334826322a4532402189ca0082097c82b15650396562861515e9009641581c2803f007ca5b802501ca007c0978af900a2015c55c950b026229142878ad9227a2a9c3be877109fa308c33487a710be110c4db832b07ce2b9c3cd88050bee2b2441490690b463fac1f28999132e26b462782c9066e0f6c539412f9136009600f8025025e52844d883af1afd04be02a805308263b943ee87e507290096a7994b70049039600f8053059a108c07294f314821ea418f813111120aec4ee89b114de0e7c1cb925b136e0ad2072d4f307d62a4c0728ac5277a1be2072c2ff025e01ac02b805100a601bc41484af1e0a40bc0638559142651f419a8afd073e3bb492d8a6f14ba03945ed4423803e53cca508470825f108c19194f3148204bca508afc825f10c4216812e8847108ca798a411526109c21284a8884704c444482bb29e62a4c5378423084212a657e947d1425108e549842314dd0b3600f94b7059a21bc238cd1b1b050b3643788a908e104364528ac0803f007c166810d0882138a206c6510a390f9e36d86dd15b90436166801f088222a4086839b93ba28e2086c01f11520b343d5810d08820c1420e839b051229921cdc7a5136e2a143bb87990dba217c164839b0f121f1438d83e714ee453c540864f0d8a34b450489d714f90f9e31585f714f90e6e17f806b00de0cd2182c8a915110b3600f889b003e57f400f810d064629141968a3108ea0b143bf87a110be1074036806b00ae01440378071059a10d421f8af114e6285436e83f1018e221477e85531dfd007e00f830507350e7e57a8a9311422bf21cdd4f30a990c1622094f3003e360a097ca6f073e284a00fc10d003e04bc9f38afd00ae110c9f38aed065a28b41918a41058a19e420e825113f2433c442843f142504be00f94f3004b1be4549401f821a15443d289b7004a2b8c9f3801e804b20ac086802500aa014c09740258882154400f8a930aa2007c52e82890049007e3c2801e804b1e944db870b00da01ac012806f00e20c1438d8531225e1f1453784a915461e240728a7f145a106c1358524860b0c143c2878914de063451643058f4a015c2218551003e2bb45378799067203940c68a2d063e2904182947f018e284a00fc12300d6007c012806f073654e4843865f066a145c184410d89b604341f38ab90f4a26dc5568721156a1e1440b840d210e14c45288a67144a1c6c0c64721821a0f9c3908ab88e5f4fac35488a92a8a29e2390c441087322a453c43e7a9e610e2168c2c51a79043616884db29e60434611805100ae542c28783e70e1e10fc238470f91521be64518afc88e32a4c44d8a96821b014402b950b0a1e02cc399871b227a308c091844300da0154029869f2a9220ac220810d0aaa19ec238884f025222a45448a8514fa1b74414880521660cdc1c8412995da2b8c5628a130ef2413c4cc899d162e27742258a4114de1e6c094467b95aa22a45404555954622a453b447189ce20acaab8397101e11c45498a89150a29f436e8829100a3fac83490b313320f9419b83c1037e1bcc2df8265069e48745264471883a22a45628a13209e090c4ce907d08e2112c8cf80e514dd136ea7984db09c6153657a852f91562a4a271c8a511522a3a26dc4411b050b4602b80510cd216041688ab1114a22ac44f8ab514f22ae42098d4c85a319a49f582d1157210e644d8ab485a319a49f582d115710fae1668aec87d34cac387874c87cf) (q (ReplayFast.packedGroup 6 0x1536a9c85398b6e467a29bd3eb0d4a0f2a297c5510a6221a449c93eb29e62f0429a95450a5d14d640786a90b4a08d45004531aa964fac58485351766090c49c853104162ef434c8bb718922ee4415880f039e01e4491833b06ea2ebc1eb8bab2476287484984af1f2e09ac1e88b668a6b110449c4531927228f42208bc10a5f22a45d9452d878a0424a33851e8a571f7490d45258212302428fc1091c422cca25ec171182d0e965c9925e85fb42d415782fc84f30e9413c84bc8a3b0e8ca60838b107a501a20fc40704790b660aa943e82bf2074436918523be10d420f83a705b2057c2b742958f461cc414a917c8a2f1d9c3af80fb03d9139619982ba89c705d418144df87da2f6a26dd1c5109a05a429844bf907e2a0a002c0050e8d0f2e00283ca895300142ba41a5800a0692253c0050d99107e002841e8947001429c4471800a14d20acc00502b105a60028168887b001426f4439800a1ac2214c00515b5108e0028d688827001425f4403800a1ce21f1c00507c50fae002873487cf00144bc4105800a041204bc005012d0eae00283aa867f001419f402f800a00ba1edc00518350f660028ca887a300146084067800a019a1dfc00508050ee60028b1482a300140a8439f800a24521cdc00515850d3e00288d48657001437e4135800a04d2193c0050a6d0c16002861e8607001440942f5800a18a2166c00514e10aee002873e856b00144c34293800a25ca13dc00512e108f6002896c841b0014149420b800a25920ffc00504f507ae00293a4827f00144aa4131800a254a097c005129d04ae00285b48253001449f410d800a2462072c0051221030e002890e814b00140524013800a004a043c005064d01c600288ee80df0014472406d800a237a035c00511b5015e00288d880ab00144644053800a42f2019c005006501460028086809b013436a8cd8809b1a2c7b1403790de0d3440388a90e2e2c8c541906906961632011d2c90c621404251402183fe3cf200fc1eb1dd50016072801f006e0134010805100a6039401b801f110200140ee86ab00aa10bc03783c500da01c40358ae11a0e11f412040058042015c9f38023018600145094023803e00dc010805727ce183a002c021049a007c0948827006e015c9f3802301ca22042d180c315da043489e86a7156a504420e8004821b0154010805727ce007c5518fe7116e27ec181810c80ab008402b93e7003e56cc010805700aa270201bc01f1136015c01093e70256143c00f81290cea209c036806b00a601c4407937f0306067c5378313006e0cdc21e8cc5148104ae00f80e511020bd2094c02100ae4f9c072801f11362b1202bc05707d504361918a4081cb007c02b80c30bee35f2061c89b003d02c6331916280af4ebc010d4f30041013633a866f1575008e02b84428043304c00fc0230c26007ca798d830e1e465454b401f906e53cc30980b1021a1b1c02680e50fc6007c09783e6803f53cc1f3801f29e6189c061913d1d861594094886910a2083409594a1115229dc5428805004104ae16194f30f5610a45768ae3209e1de44cc8d3d0599039630994f3016204c409580e482630f6c095c7a5112221a44078418825302c456288a9294229f2061cec3016251f435440b1906a02c2026c01f00d601c4a79804d0b3e198c0618e3d1f964e7437486c70daa04a4454823d07b504a6309805700a62b1407287410bcd043641f88a501c90136a7982b48047007c035807100460434a79804d0b3e568c095404d8046043410594f3003e164c02680c395aa2294094404d803e008c086820b0b261464a7986cf273a496471e81310caa2ad45098a6f133e26844e9839f0dd22b143d58aed095e280c3d282ab058638f40c18fcb00ae01540288053107e20ac49c9267115a073c20e8ae308ba0cdc1e886ef12963bbc7a38fa11106030c09f89ff0e3e0132098c6b50d9e21cc4548183273a53cca5082bb141204c48f0839a84171eac00f858b0c9a193c21492a515da44f455a820b08250436011801f021a1934195410d95b253cc6c18afd0bee194c17a913d154d008e00f806d00d6015c028805300de01c401194f3021a360c3878afd069e2b642fb880f0886048c54b91590cb62b2441482f5299e143c5088a15173619a40c1819f14e60ee41828f0f0626417c01b85e9066e298420e83ef1add0ee600f805700aa014c7a88f610e121f0c7b54305901e162c0f381ff0db2263418989a7041a0cdc9fd42f5803e01ac038859f2a8e1abc7e5410da9e6015c02887ab021a2bb456a87130dd24e7432d8ab5158a284c2578f0f018e0b364ee8a40821b53cc00f806b00e204342cf82b5ab46528433d410d803e164c33187ab00da015c03888a5115204a437489f31f9608f4086862515d2410c558423d8dd21eac02b805100a624e4a5086ef05760c145048a7d095e3c3c7b081e71fa104a633d8ad12a8a17dc37d4023847a007c035807129e60d3c3d580230dce20044028af50bee24e456284230b3e10a44c88128804753cc00f858b00d601c401183d90a3214042cf8ff713220b32011d4f3003e008c15a87ff100e2a6c2aa8a9f05ea293a1a7d4f31b061c3c57e8a97100a201c5738a6105eb1ccc09d83b9081e335211ec01f0b1608f417a832b15ce1404a798d8315fa17dc1df8ac9092e147c4d442f5803e) (ReplayFast.packedGroup 6 0x31fa082c3a922a501663538059127101ae083927e806f0c6c16c905505a60b5c1a389288003000444d94f316610006599806b00022ca4a798b31150616d4407882b04164fac4288371165619a438d8b2d0db620140828b230a0215cc5939069135200dc41483e513322c4c85983c102760cdc37982652439041643493eb101e20acaab838706e20f2c3318ff70ae901aea79800116522cc4541889b0c42186c3118b33164e20ac10593eb0cd62cac354880500d616642c982bb006e21340828b1280d70004594861b164e19ac09186230c42203c1e882f502a201ac591878702fa1352035cb3100022ca428c906907ca338c1fb82810b6e16ec48d40198b4a0d42000c65b0032169c2968695028a203c13d8019028a14b432d8001015e2c8a000c52d0c7a060c00c8975166205141058b2b100a1ddc36d882b039e0cdc49c841d00d62c6c42f87a50cb62d2c592886b09fe194c03b8b030f120aa40008b0b05861e844e18f94815f067441581cf0d2a2d2c3c380ae828b25d4541406b803225d4598806b12720512035c65b0b4e438c2968019111625d432d863d097e01ac59783d3039d14b600c897516624fac0a2c8a5165d00660a280191662196440a8d0a803300640a2c1450b711496292884510823aaa292cea910863ae2288c3452965141e5f480c7199510de21b8203040a07f4762438f907a47a41c744e59dc2080479d4403821214b4590436b8ff21c1219fcd111a620fb42bc43038f0e13cc27d85448167171c05941978f0e15220a9d5e92be232ba059c17b06620c0c03684fb1a2a065c05985bb2b0902ce19e833102f60c0c199898500da13ec05994d5024a045ca5086a702a507aea0e81ea82a716c40a9419782f601b427d833106060ccc4c2833d0166065ca5086ae832f0cc40bd8303067a501c2e394d5024a045cabf81970b05054e0a98558867b187430c806c81330cb414180990f0e14143d3836b067a0cfa1b5c40f06660dac90e83b7039607aa1f8c4030b0909c616383f10ce2061c3e58271079e22dc3e689ed0ea912f693390d8896f082c15244038a12100c31190668953501c8e081d0892b224c35294b883db06ec24f40e381c61e9c0f64485890a40d435d9030890b1b4435f9036890716cc24a434189fe219416491730f423732112c34104490fae40c83ea810b0214314431b88a60c6a23ec1750add10ee44085248853141c93243d9822e12f20efc1df0dc10f0e2d286de85eb045c5ec415fa266057a08ac117182d00b61a3802d022a297a16dc117090d094e21c8510844b198c1ec421187860a120cbc5b10a4105fe0bf86cf0d963eda0bfcfbb0dae40820b8c6210c460142092c3af106212a208bc47d090a040c1918331024a18c40bf8831251a05c427288590c36093408b4125824a120c11282f508760b6c191847d02060844ad391cf0f4a22549de92a104a647440cb806d0d5200cc2cb84b708510896112812485eb04941988483090a11f417a84a522720d0c0ee817106c6431c1c6806d29d652aa092c4831d5a0c8c2de8125294225422ded4a105eb09342c14125865a1934241848508fa0494a508d311a2215e419c82c507da10aca87900512962c5c37690cf13de22142ac82f50b7a226c69a877f0eaa0b943258653015250c465645bd8af210ac6988d1107da0ce4a878b1713fa341433e879f0caa516c3498cdc8ab3156444f8d5c824b528423e84830c9a0cb409281dd066212146988d110af210ac1f6865f0ca21aac41e8b970b7a05dc0e0806d202e165c36590128cbf077433e8671169e229467842f59086211480d82f5202904960ee8a59112a049432acd311a2219442bcc579113635aa328c42b07da4062326c64d090611f4196832302d9193624284830dfe0934129810308fa3ac49438d7729820d5c191864c894b4a8483c8cd687d712941f590848c9b53ac1574431885e10c426d4211a2d208448e74101820233fa0bfd3ab088605fc4c2463181921f943f682f510a518a640c84a525521c0a30fc7e5128d16f635e85bc8c1f183c7ac8f7f03ea4062307c70d1ef6080c7984087817626e4a3984f1010d165630d857390d2165449c83750191145e1878f2c862f15cc18b851704c517fe41789f08a9f09842a745f784c603d22f4c4fb01c9047608e81a684db4cd4136874c8bcf4f3c95f41058302041431245d9a5da08c22dfc9bf123916e65f78b328b6b2ca43278b308b3f1db478f458d9a0e10de21b81fb03ee3b2a21bced904023cca13bc80f070e280209ac81d210a09dc09a415f886e0ff40af4575a1923a6c2f9431b8f5e0a7482a82d90636131406b81308adf17fc4189368834310ac2818687030e55e43ea87c90f9e1f5c3a74159834205622adc5930f4e1e1c6a045599992229466545578e4619922aac1552b5d02be4078079015e0d141a3834e8a6f528c08e81d48a6317642dc85d68a5f22944548c3e837f156c0df44db89b653cc5e044db914a06fe5df81bf1786136c44d8bc089b72efc0df8bc327ce228c5d941bf8a5e2edc7fb882b037e136c5e088a929422eca0dfc20b177a14c45dd8bb90a5e2edc38d8537176a413c4cc83c1037e2eac8d58b670aa71e242a6c32f094d06fe2988bbb209e26641e0880f04162ef4335882b10d20cec0df854d1782201483486f311520f941328b5d1765))))) (q (q (q (ReplayFast.packedGroup 6 0x43258b4b0f4a082c36786b50306566c8f08213042231ba0b1c1250c96489ca3b8c572a8e3f2c40781630d5d013e02794a1042907e636786b50c9608a40fc947d29422d2c000922518e21c7471e41f98592344490c8cad20be38f40fc82a5030633ec19c815f079d08a632582ff024a08a491395671c7a551c63a818323c20002114c939083a0494a3e93eb2752082c41883c50b4e0c4c407821306ea09ec429871b015e2492108c873114a22a43bb81fb04221d44a8782a5066e0c4a108d4a10c9621bc4a583c10422085691284a30411084618988371a263b0c9d48b4b28fa20143bb87e50ff20d141ba827b00f2214c1eb80c30c7a1c6c378848283f722a444d82c910de1e241968c0724321ee4325864f244e321c25195471f96315c407816309a507e6839901107e218bc55241f78dba57ca078c0f112fd05e60aa895a82e704c4189416385c20d240ce813082bf0b1c1f6894b0dda2a8209ac6710cfa321a097c5a310461b7486584d6806f055401b820d0ae9046e0aa8574821720f42c440ff87460b6a079c83107c103c694a927319a103b6418837b0d0217d41c140c58a9a14d205ec8310831027e21781870e950266411809590060ce4344408b8ff20d1408d812e80d705c424e405f827645dc03d85d680bb320c61f81a118e10086045858d00423b8a006c1f703f63b42004c05f00ba01ac00680bd0ad60bec04a80e701c2002488b405f801a02f4035809501ce0174070800929a10176006831f01d9016e985830b24220c7c0af400d801a3e9403580091fc6017c02e80e71bbe0ac43dd809f01320b7c18f832d05e60bdc05d84511f363ef40628729137a2434139826f069a03cc12b83d1053e13ac02d84432281031637386eb19863f3204cc7c10f7609fc158933907321014183859b0a52477c21a83ab16ed003604c8ef502160314143806b00123f8c6ef87bb013e00347e984eb01e20bb422883670ac61244a1584c881e300247f180991dea027c0358ddf0f821eec13f810b06023f2406280c101e203fc7cd80e70732425429e89591f9a1c043758b3d197e112421f836d173e54e44ef8fbc81ff0bcc07f933908da08c43e0853b13ed042e03580091bbe1f043dd827f021614ec25a8a5b091e179a085c0091fc6027c0358ddf0f761f0413f805f00ba3f3409a8f9b05e6042c12e8404826b1bac3a685bf0e51042e179859081e301ac6ef82ff02161f043dd831f04fe101484a82d301e1042e6ef806b0f5205a43e0831f045214f424f40f19f9a01ac0048fe30b223e6c3758f9b00b60fa204cc06b0012377c04a80990e0e56d41bc8aeb062a0c2c2288404813303c404c806b01ea159c04a83791bbe11446514099813203c403580951bbe0c2c20282df05e63e6c02d82a2813301ac6ef810b08da14cc04c410b81e201ac0738ddf0f82042ca1182ed0bed042e04a830b063e1012078c06b1bbe1d5c3b387a90bed01ae0358ea101e23f6436080091fc6377c194831f0f121eec15082630ada165c17482eb013e0f447cd8fbd01e6042c7d2945905f9042e0048fe300be0174ada940d2a0a1c9a035cea101e23f6436080091fc6039c6ef806b0eba1dc43b280a10ace0e740708fa505fe027c08584eb15d61244308917d0429042e0048fe300be0174ada87271376244c148406b9d4203c47ec86c11bbe01ac04cc5930bb101ae04c8ea101e23f6436080091bbe184411892ed00d63e94158826128b20a7a035c0091fc63a840788fd9013e1b046ef823125da15447e9805f00ba56d40358727137625ac9a784b31f9a122495f409f908621047d781691fb901ae75080f11fb21b046ef823125da165c2a8809f0f7600247f1805f00ba039c3738725137625ac9a784b31f9a12242f382b700d60844ab9813505520ff41dc40999d4203c47ec86c11bbe0c2c118405b9f363ebc1aa88dd03923ef2004c7c300b63f6405e80f11d42002417f830f06223e947e4810b05e60bdc7cd8fbd01323ebc1aa845f04d90266073809882170024076c0bd062a3f640788ea11bbe0c2c2b581f90d963f82004cfd901e23a8415f80bd01ce377c07a930b00120cd42b5816317a2153c27788b107561b447ee8175087e0e2a04cc5e912cd00267ec80f11d420bb47ec80f11d42377c05e816305ee0bcc16f930b01ea0cb44c88283088a4fb40048faf24323ef42358f9b06aa02f47ec80f11d42039c985805b00ba20fc15d83a101da24f47a78ad322d6042c7f081cb1e45002619680990012259a0b1c0f502bf0a0c2b540f386b60d5479181791f5d03b67de805b01ce08ac03f817302de3f247bc8faf047e3c8c22f83fa813302640768fd901e23a82076c0f301de3ada04cc163017a03d43d38098817b2e547ec80ed1de902660b180e7017a03cc5ca8e7f013102f60b180e71bbe3f640768ef5013303d404a809905ee0bcc228850d02760e7a04cc2bd103a0cd405e83b70506057c04c416386360c7c0b1431b9fb22e540778eb7012a0c2c18a8e7f01ce0c7c05e81f90d9e412a0b1c32301ce1ea407980ed01e23bd47508311012a02f42e4878720561f1490c83bd057502fe0b180bf262905460d9815085b310fc126855485af412c36b8fe082bf10f401c410582be1024144810485870d9411d42a9876e0ed40284151836a025a082c105243105163cb8c770cde) (ReplayFast.packedGroup 6 0x9e2203c279294222a46194105880e0412244c7d30581120e241889b0fa1120e1c488a305c108f611e801484e320c403442018c9e09c200fc201003d06c60d890950bad05462e58150830313ec0c0805088d7275c0244469845e06dc77d4101a9e6040219fd4f3067d117ea798506888b53cc2bc443da9e6156221dd4f30aad0056a798014851753cc145441ba9e647aa08cd4f302310586a798160883353cc5414409a9e6160a202d4f31799100ea79895087fb53cc69843fba9e638c21fbd4f30f8d0fd6a7988d687e353cc2c343e9a9e634421f0d4f313bd0f4ea798ad2879f53cc4a24153a9e6054a1e5d4f3158d0046a798010877353cc49743b7a9e62e0a166d4f305990ed6a79957c874f53cc53143a1a9e6216a1cfd4f319190e76a798cfc872f53cc5c64389a9e631aa1c3d4f317c10e0ea798bca86f353cc5a44375a9e62d021b7d4f316190d9ea798cf886bf53cc5d2435ba9e632aa1aad4f3198d0d46a798cdc869353cc5af4341a9e6316a19ad4f319d90ca6a798c96863b53cc649431ba9e62d8a18cd4f3163d0c5ea798b5a862b53cc5f24311a9e63412183d4f318810bfea798c7285fb53cc5f442fba9e6338217bd4f318f90bcea798c5e85d753cc68142e9a9e6326a172d4f319950b86a798cae85b353cc5d442d1a9e632ea160d4f319e10af6a798c84856f53cc20d42a9a9e630c2151d4f316310a46a798c0484ff53cc59b427ba9e6329213cd4f3188909d6a798b6884e753cc58241fda9e62d620f2d4f317bd016ea7981dd001e016c0e8940703c622543a192190c3607440b781111d621b8c0f2885480b703440ee874300b5078ea79889503c61d0c068800f03ba44e4a5682db075e07f4985831d067d07f60e8816f03cb0ddc13741e383c607940f881fd1ed907967d981e51ef509b606881dd04d9078e0f1901884df1b8c08584a884db0c8c79641e39efe078c7de4267865a099ca79804f2431099e20a83a7022a09d441b8213288a21a43d2841504ce1e2440e813b0b4e0b040e842678f4a21a43c4827f00a9013e1d4813b009d098ea7991eb192d096e1a2825a84bb1b2c12bc6d1204908fe4188a1d057601a2115c92302e108a6a798547125d08565218240842353cc69d41898f0e1e9c0c441fba9e622a452341f3a9e622a44518b628313005c2ad4163906214e420b406f93ba01ba0a7c4210ce2295209ac18f0266053a095c78105a103ce18b831880d32134034807081db05d407940d990ee54c47e440c58a1e1ed409540778876100a02ecc9104163222027c41519cd007645288a905920f1400e804f10d220dc3d2947d29423b0c68980010cd2107403b8c830c9e061c06c80ed04e20f94438881d17160e9c02e878904f20cbc160805104aa165c3e284fb13b501de02788371a261074761866928fa22a4a50800110d2007416482ff041601bc0768bff067201dc3c480c481db0f1443780d907de0a2a06cc64f1b9101de1e2886f13be22a48af950f17fe2e1c0af8c8080df20dc689947d10d22074109833b0752467c03c80ed0b7601da027c01d1152226c16482ff078a21bc027806f2432000422d851f190e04d43278dc907ca0fd41b6872d01b101be027801d114a226c164886f024a160c6778b4f0856193c5f98dc9174e21c482f81fa809f226c00e88a5009e0494677864f059221bc0378cdf2ab234c41f7832d1a221dfc8bd89eb13ca11a48468cfb294e25bc0c18d0105b2219c664406f8c9e229444d83c510de168c335955b065a34c46178b831a220ce4834917b195a18b42348c212a4233ea027c01d1152226c643864f00de31fc0a2886f2432013c19d83a906da04ec8c8871b0e660dbc1f2912d04ca26d2027c86f24320bfc1e28c070aae201c8348c6d0cc6499cab3804e80df0074454889b190e193c4379219024620c41e2817906fa186c35085571566013e63a8bdd22590076437801d00de013c90c8121832a031e32d8313068e0d141df40778a7e0dba027c06f003a229444d8125009e551c656404f80de049400e804f114a226c16483c510de1df412681952ab60cb46988c2f1706344419c887513d61bb403b83971746048423f945680ef1df4452889b10de556c617887513d224dc4f586ed13ca34c40ca824d087e22a442f82db05c60b9413380a9015601dc32d81d280ef06540ee8121039a0d7c32283891992375ca5e406f90de007444d88a9009e01bc092858320be10ac452889b10de34c4617833900ee0cb45d3406f85920bfc1e2886f2432116c28f883100de301c3dc8777191e2034399807310a609941cb94e080df20c4435881d03121a0492d401d809e2294454883728fa5284689948500021074037816303f20f1443780152b220072037c8371a2610747618669294222a4a3e80010f4a3afca42804f10d6229417f83c510de14243c384cf03f201bc25e886f078a0054a6488a90592558c4a58b17126627bc42b8c0118de1ee43d080c723c21d1436b855e80df0054000886b0fc618ec31b806f08363c047be80c703e631c43408f5682c720dc689841d29420b24634820b02c607e62d38212803b1df41a0801d17f5058e5fc871118cd013e45288a9113621bc325865310e607e43c4804f02c61e94108806f0a2a144c0b9421190de226c45488a50ca621cc0fc804f02c624e420e812528fa)) (q (ReplayFast.packedGroup 6 0x2600480f92b4d0026060930b27a6002c004807726da3cb2005c05b1ebe3acc7c28fc9203205740ef810f0d1d002602d930b08ba12b400580091f923a847bc8f4f011a0f1c087867f11ee23e447588cf0ffa4c147d782df07460fd2005d30b08ba12b402d81d100163cf474b80ef03ae0374482824702d6171c7b340dd919604f4983400b88ba4c2c0058e991d66077c1e3810f11d2033447a80e70316022406e400b82ba117407790c51206241447388cb0282002c056813d85be05b41fa411187ea12b2060d3d301824c2c02d81d102de501c0eb81110a3a09bc2e386630bf2184435c8f2d17ce0fd2088d30b00b607440b781111d620004796934300ee119a060d30b27a60e140e8816f04dd029607c84908143485c690821105c90196148839704d60e7a020c001032a0af2014c125014a10040508041294200a423f8475022e0f940a4832d06460ccc198840f080610ac16483fd0ea2252c37680650f0600741ce8aa105b10196201842b05920f941fe87511296433c442843d0f4e05340ee80651fca4f8413e803109a6071414186930aca56dc545847126461bdc117817502de2722032c40308560f940a98fa900ca3e4c77580c1027a08bc7a181b30726167c410815a827b0b242158669027a057c0c182070799057e2158f6f030e0ff400e88211aea0b020a9c1dd02a61a4c28784d3141a057c999940702ae020c9bf81b7037618ec0ce943105ba00c48b0415f845e06ec36781e882a71e9c0ee83e50d56057c1178469037607a4a18815282bf07742fd802f0daa2d320a6c1dd10d629a46a28dc50d5a079c0f08d851b4a18140dd869102a6394a052c04103ba5284014847f08ea045c0a6804b10d6029435681490ae20c8c201842b14750536207841101420104a50812502920c8c3c184030856007418882d905524d841ce40a58fbe17fc53440a1814a02820a4c4010889029644f80a48097146c02540a5824a0294163889b008210bca5080290cd20f941918403081e0a94a638bdb1296209c41290cf02be0d44080888506ce525421e40a591360494196835e808352840928409014a02840208323065a0494014866908fe11d41f2889b06be0c54207842d0f3e0a949348bdb1296209c867835102ca4372052c89f00810286200812529421112020c04106460494a50840308020074222404186620c8c1968125294200a423f847507ca07f418882d90802103c17982a910ca0ce4020814d06220aa440182fd05b207f422e80a501420402052c3f7058a07f436e879b014a1a6c25e843d05c209ec3c08b46814b0b0435381f72a7e0b82050c7830e561e8c41d92771a3e0292020c2f310ca0aa419682d906460bf41628331024a1a8434b843d05821e842818041073a0284a75883900da18cc3f29540814b0d8438040a1907a12c2042c6db1542249c3ed40698f8a13c4a4e4029aafe00a2030c31714222312014c323065a0494014806108ea045c1f2840907ee0fa42018677058a1004207844507fa0074215833907923f2458b86cf13fa40e411682170cb60b02014c069022e11d401482372b06018423f812506460cc40dd951f007a063c0d987c3053e4da2034c11708ea00a40f682368053018408b802903da01a40dd803c80d305d40839369014a11f4034403d807a0b5a014c149022e11d411c80f9022e0c8c036831b25da038401480a1227e045c0368323065a04940308475081e4f8404289670f861eec3e084f104623ddc435818c810b0184207806d024a4e1c042950903990c6e3d385970d1907361968061081e3f94191812508ea06361fb83e9080611141fe801d031a227c0a6c14d06ba0e720c6c367066a0c44135866b085a3fe20a6c89f108606341ce406188fe11d408b833d093e259c0e6806100da05341c743198cfa0fd218bc7910ce50a8e21883b6845322a4114427f87f6136c1798427060d09ce139848f05e622841a04273860e34bc62141fd804a0c6a0dec319037a2c82002c65b093a190c0d98004804b528420c83b5004a09fc1b886a9062e0c64105806f13ba07f4151836f1176154c139427fa94209fc2ca834886e34fac26a4317a7ee00041a588ab0691009601293f708320d2c012c0251f9638f432b80af09a909fe4558000804b1e940128ebf06f1009626b827f2942000426a89b306ea00944078371062d135e2d384d50c46188426b83d104e5135e49c841d041607f4415880f063201d410982a2804b18ac38d88ab004a0d2226ad4a108310dd61ba84d511362d0a26ac3751152528400044cf94a6334c2ef42d78b620b5a264c11712cd108e06191428533196c364403ba392111c83c81b3033600ec14c8422897f0ea48aa44b78b2e54f2247c8a7113a3172219c48f0ffe12da1c5c11728510abe16d8441024a0ff2145c28b17fd0a7e2c9838b0c2e56a4295829f055e177401885e68563145c07c830f0562131c996400d98a6003427243618ad21c52156d5170ab905961438432808709ac4b48937235641ac0218361055a13840b241d983b2278a25ac3f907da0d021a8c351097e337a1a8c4b5189a27745eb801d06a112d61a884b5097e4fdc66f44bf91360d4225ac8a918f512ce40c86328923442c0b340fd8f0203f213dc50309fe09ec17083892a3609fa247c807100a2fc2203c6a102f109e62038c471136) (q (ReplayFast.packedGroup 6 0x22604488a31a960bf2044c8ab0629021e0d4815081071044043407f8f4e1502017c505005d01b6004929080cf0054145401f8406007a030c7ed06d5016e045806680a716a4214404d8efa1032022c80f0a6100be3c38462805b19a403040298db649d2013c641034d002e93e84d8801300a40168009067a0444013800b0b4a20f430585f3097613bc27580b71a2a4dfa016c009067a0444013800b012a4ef407c80eb06ee04941969139012a045c204833f03c6356c041832d0666045c3e087bb0b2e10e405b886b073209ba013c00b012a00241918117004e00b4036814b2b5e03d416d83310666045c02981d0805b002c19180090666009c46081dd012a4ef419e85a50bc2045ca75802d2b5e038404484d9024e276c6ad881f009a1adc087814711ed00b60aa8008804f002c04a8009022e0554119400b80120cf407c8095022e002c013802d0d42206c25b806c805b025408b8487005a0ccc1d5402d80120cf40058117012a0ccc198832301f2009c01684bb107a17ca016c02d097612dc34987a70b2e17ac3b18649236200ba016c045090d009e04a93bd065a0c8c0928333022e4f4c03f8ceb27b2131c09384c102b2028a005c11706660cc4004833d004e03ac02d8095277a03e41968125005a002c09e405b8f861f043dd84eb293a014c331954d2b5500b64b3849f0f861f043dd84eb0cc65272013c0090b4a0cf404a8117277a121c016800b004d00b630483810c0d009e04a811700124ef419e80f9065a049401386ad0c720cfc66040278b4a1a5c26c400ba952064c356400981f20cb40928333012a045c01694a10012016c05f802702ea29b41f58fe5001606549b880b3013603fc47d409b844617f49b88581105a29b427985b70b8a06e40a6836505b5002e0168125004e17f405f8009012a52841968117014e07540e886630cb6002ca138239013635c2053c02d024a009c53684f3065a0c8c08b85c70166075c053856a804f045c1998323065a0024016805b017e009c09c85c701660cc40a085cb1a2a07ac2b5810103ad009e01680bf00b6002419683230666045c01380eb01ca13b407f88fb001604060c882270dca0382075c09505b5009e01680bf00b6009a05fc095022e05a4243405b86620ccc04a818105b5009e01680952942002408b823b0466065435391170666025408b84870bd613b40724009812a03e401694a1065a0c8c199811708ba0404013800927a602cc02d86ab0d5e196c0ce87a711f60aac12982dd04c2503a02dc05b160e0edc151831910f5016e1fa8061017d002608b832d005a009c07c8101012a5284191845d05322314355800900b602cc1fa80bf9f7a3cac7ac80eb017d009e0ba934d280e540c01341018662025408084a5269a44e2016d4a1005a04461998095022e0eac24340a3867e1ae2013c157004e12a2016c32d01f2047c32d8125022e00b426486ab226604f2016c11101f2049404a82db0106047c03d865b0cc60cb419183310666045c3e187c10f7613ac27885970bb6187c38c882d0d4e1f7c38a82a108da0744051802d0292055c1bf8193067e400c78190190602100a0a4c02d291e0e54a5581a6822303e404a82db065a020c19983eb1fca047c03d865b0646045c22e81b50b9e072c2e8913902921f0c2cb882d0d4e09b40a68365291e04420a6ce8f1cca37f472183dd1a51052608f81b5227203e41968125022e04f619f8d5a823f045ca50809682030cc4199818102d2059c8d840ff8cc60c0a07cc0ff012b025423a847914f5025621f8095064604942208403003a10d422240e384ae408204ac47508f20abc08b8475088205240928095065a038c07c8435067e19f481386d51f7903e61968095024a110423a8479022e03e2071c32d012a0494220847508f2045c07180f9862210d41db811f0f86356a071c669065a0c8c04a81250292110423a8479083a10d4071889f06be0d0407c82c509be209c080835081c70c540df814d04ea047c9b092690f86079458b927713fa09441c34095824a0524220832d012a0a9409e84410646100c19683e9058a038c21a810188061074222801d0ea20c444a5867d0f3e2f6c86790dd104a22141438101220a0d52071c40307ee19dc21a8445003a34cc1884095824a052423a8479055e11041918403065a0ccc23a841d022e229444f83e9058a10d4222926926c2252c1ce90cf0f06221421e833d07ee208c04a953f058221ac32d80e30166258a09ec435067d03e609e80f8829b06fc1f6827482931104060414182f6261209ec4b5054903e61e582a481df098c20d91fa81bb06841c140cd91020004060c125081101de03b88a3018203340f98421084a037445482f3011a20c41a1819b05e20eb420940dd91520bf2066c93901831174a5b8048811b0bcc8e482fc80ef01dc0608939011a47243d48465114622a4179883106560e7418f82d906ba0aa440e925b06da264c39e83da811b030403b893912760232060c193114601dca3e8465011a1ea445482f310620cac1ce831f05b20d74154857703662dea046c45d115209fa03bd47d08ba0122005c66328c50026985800910da21a44358e571bbe390c03b800b011a087c0e88db1280e0f1c43487f30fce21b4158838d075e06f2046ce571c8611849858d2901de365406693d31b61002e00493d30e85) (ReplayFast.packedGroup 6 0x262402595212a7e0f3c8fc40e58006033645282bc815f02bc064c3291792007461f40af8c2a229417b40978206016603f800704aa05dc8f6808105aa4ecc064849d038e5762003c0e5101e02bc02c93eb00fe050c10793eb101e000443687eb00f6025c1f283d50212001c12085c1039203fc066885081ff03fc2a1804a8213203c1bd885481cb02bc02c93eb101e000443685d30fd60f8c084852301c90426057807f00b24fac08440e58d020392057c80f041e01fc057834b0d56042603d821881ff175c0e4852680ff21b403f8939060a203c311862101da1aac010811501830f6c060407f889201fa07bc39f191e320463c811305dd01fe07f807f0b320386407822a80ff03fc3d380f910da26dc07093eb056601fc02588c501ee0424293807b0ba504263d394fe81ef1e9c096844301ed03fe1828623022a0c1402c80ff021221b440780ed00022d4c120410987aa4fac31181150202111c067c80f019e248c2dd807b279605c2080d3eb0c42188c407803d00f60f6c06740ff80b20c14436880f01da188c00080ff022a006a07fc30510da203c076805920ae0082003c001000e0f5410a40f9865e03cc3c480f1847e0b341384073861a15ec17a83d916f9011e32e8e3d008e06740b940638c4e1bd416f834d13f227d4543893320de0e7ca63926900e620340008041083a16ac149812900c503be164842b03b1032e3498a1080bf017c09d88110752032c54a40eb85ee413c15e40e789fe140416840dd860e0bfc06e82bc809703ac077838901ce0b8402580eb01ce51f417040ef81d6039ca5082e081d722a407580ef01ce049443040efa94203ae075827901de00745e240ef81ce277463640eb8512039c0048c6c81cf226c4408483024a227c1ad40e3906e1e94448844b07c103869bc844b0d55033e107845a8183030400040bf80020e9c05f40a181420f3c0b088a105f612bc17540c1a7a6006a059c33b04ce1054a9540919152012a036c001280e06d40e082408097117403680910f6246ec034845d00da024441b94851fee125420e89dd0f6246ec00088ab066a0d4418a85a30592026c1f8804b0a02053c0ec8a1907ca03bc19b82a504ce54aa04dc6632acd024603680031152026c45480010486024403688ab13ba0d542f88314813722ac19a4091851201b422e806880db024400193eb0b2a1aa2017c593050600bc282806d02fa0bb478681968123000422e82430aa6024404d406d8f0e01b40c4409b869601bc1f082b727d61a7c1058939105621a44078681124603c47a08f91013602be2cb859900e208fa04dc80f1ab63edc0bf81710b8e16dc2e180e71e3a08d47da923f1f4e137447040918aa627741c54083a2e2545c8d040798cc602ec1268b730272020a033c8a907de019a025c35b11560e22018cd5b05f20ada00fc01f114a22a45e4401f803a01a200dc01f01d5000e41b87a503f2000c76186950d3a1a64000801b0cb600c40cf8199033a18f40258787041202bc05986612942026c15b81db017201e404884550a22038406193330942175a048c2dd068a09841c893330362124203cc00110d2288458080e103620c24248404b8f4a07e47618003003600c40cf88690cb618f402540698a5e0d04455830680c70bdc18e82ff13c20e22025c00900960adc48d404b85f211440ed40318cb638f49bf851503a62abca13401b9d861a74001865b00360bd4048401b8f4a2244001865b1d861a743d282f50bae1a642d3801b1c7a4dfc3ae851309ea01a200dcec30d3a07e43d2847b0d321a54001865b05ea175c86f819f033206741b1801b041202cc5a2834e803706b476186990d3a07e417a94a10cb60e9404d80e304ba1b1c80f40078002076c9088b068007000c32d8007021a18f434a8139018607e406095a30366528404d819d0266169c66085cd0b9627141cd862500f20f5a003d4a103f2026c32d80c1000606cc0ce8869006204c40318cc080074e7409c81330cb6568c06081f910d238f49bf9509077e145428986952942026c09882a7039e018ca03875d00021e944348007099e000c97380cf2939001e3ae804a80071e941a98269099e07248dd839104b60adc14d84d1065e0d5c52582450d8e09a400d8003000e13e4273401b999e3a7c0748ef0800f006c00386cf06b1006e2928eb900363a9a060c177273a0452010c001001f003c060802081ef3c342bf8bd126c5030607b8895018249848f685e30091030630180c10002121410181f51f121b447c540c181ee03040bb82548183225407b800101f203040e383df0c1e03fc7af86bf1eb503fe0008109078e1ea418f8273136e15dc1f040c1800203043618a6a8183225407b947123da012450293b3018103e679e86bf1e7103d641b8ec2818319a446294e7062d007e060801f1d9607bc7a14021886e0082075c0eb10f503ce07983ff009103ce167840b27dd03960ee83170d5e0394075c5e5196d03960ee86af062e21ea007c00f046e0002070cefb16a24a247a040cd8f7a03ca060c01f03e2081476340bf8ce20b02000c0010182528400040258b3a2f52000c025000102de0cf863e8167128c155402591520092053c50f26fd00162d38004804b009406681fc804b00940f940a382760f8204dc3e50cb608f204ac8070865022e01984c3069d022604491330705)))) (q (q (ReplayFast.packedGroup 6 0x203c03d8365041e213c05e83b30576003c2ed81b504664f14069801d103d003e03d880f041e1cf41d985cf07b620c41d883b3109e0aec012873d003a048c399880f008a01ec32d80bd09320d942ed834724de4d8c096802b0be6003c15a80d9103e166404c400f80024de4013800e804b203c017824b0999007607388a901ce006e068889b003a024a006c03d0cc60124012801b12ce20c4006803d0246070ca6580fb1062203c03d9557017a0b0a001c00301ed02fe00180be8143000c050400580060012016c0030059039e001827e81cb000c114408d80060232071c0030911021e001808681c3000c0fd40df8006051206ec00308bd035e001843a81a3000c20240cf80060fa203dc00300f5033600183b88193000c26c40c180060eda057c003140d02b6001912c8157000c35740a380060e7204cc0030d4d025e00186aa812b000c35640938006310a048c00318fd023e00183108107000c17e408180060bea03bc00305e501ce00182ea80df000c174406d80060b92034c00305b1019e00182c080c3000c154405f8006301a02cc003171d011e407883110a1009600690b10006012400d800d03ba00f4091802500fa05e4416807f0b8e058c19783e1056e011c271887c808f0f8415b8f5926263caa012c0e10091006e006802500910036001803d0092006c00681c7035e0084023810300ce01640394047800604fc039400d801a259c00d80490c46188408080c10041006e1ec800d0092048c4b3880f0c3603b2006c049001a186c024800d007a048c00d8003105e2154428806100f6126200dc80f009100360018047001a000401e80490246203c331807b074a02f400d85230041011e0248123101e20c4340400d8092048c006880f01d900369308049024613dc06f8069007a01b4000864b001a2c1c00192610cb6033c003831f20ca0f8201ec003008e0124418805f00de00f404b810307b215ec51f852b00e701cc22d403d893e00f40b48107047d01be023804900ce186c24f406782060f6417a84ca80bf0124418805b039d017614d89ae808f0124023878700ba1674078405d807a092c07840478092011c01e80258492092c01240478092203c9e3873d0c4213c49d085d4806f186c023400d801a14840dd8240801b06b40e3800c8017000c09086f51062114c407861b0b4a0554106803700163a6c9948d09027206d411980d707b60c3c25c83268093000c0244043903a0ea42ff4025857609c2011c13b0aed007e20e80768033000c09d875b00bd004e40c80ae80071e94011800308ba004c000809508d5004e00181dd0121000ea5080031fee007a001c01300960064001802501f20e5c3c0801f2906000415e886301ce0bfc1e9804300ba0e0c162917312f643d483187d50355017611080248087009400c82ff0f4208841c1402593ba006418382ff0026012c2c7800300ce007c049804301ba0092021c38300060af43c08779072e0e7c0ff82910672020c04c80008033019c001806f00ce00644528c7080332294009804b00060f4c02e89770efa4224336801918c2007c2d2883500ce2a3464586db100a020461f80f929060a045c58001054a038c33380ab22f609645e489e903060614227833700850206009806700ba006464586db00961df400f876f179211640008201063e2e2a02ec0130096007c0338999114a11ac1448001146e30fa00cc01f103200643c186e700263184025877d10be169441a806700060f4c4bb8933114a31c4336858f276a422424b873b0572017412f86dd0f321574047855f093603a44ae88cd015a0b7ca12929f050230fa00fc0670126007c17b40138026019e2ca8066803f22941a840138102004c079831f003d020600980f305fe0c7c183809305ee000c15e83832a220096235800080271464049800310d2032415e82ff05ee19b4066839f00260e0c1be8003057a140c43183970ef61b6c16287a120c625ec87b89ab05ee0ca4148906b295e1b4c4eb86850001004e17f822108b220d4331800310d20c1c01283e50146038c40e8013010214da012c4590002000c15e8397058e03341cf877b0b4a140c068891f01ca252c433831d052a004c03282e28027169441a8869043602c411280250025039600182bd030e4524109829081a3061c88e908d0c6a1f648cc40c9914a0322066c5a50cc6206480890731732006409d8aa48193024c001835119062e2c235800104020a2461f40af8e561cec86f93a2812752842f080928047528401140998f4a5284a3a82f68047008c9bb4095a7d61a8c0334093906e008c689406f914a320a034c00100364d340684067804624e2026d0df0126166c2a1402f8b3a198c2734023800621a420e844b08ae1154048800100d24fac03786690d5200bc02583d300464fac334806f00060c1c61c8c37012a41a42a983e08047012c04c81870046267458b804d0522068c1c1404d8a02019c0264099857a00745e3406988ae000404884550896000c06480af00d2033445282f7052202641c140af8896115c22a8091015e10740598069106e21a420b85a10676000c04880c9000203943388187114a0bdc1cb838310460b1c07780f50d52026c02583d300461e0407e8a551b82265c18e83e51356262c87c872b2a561c6c8d7839e81df0bdc0c386710f9a20048d480ef073e) (ReplayFast.packedGroup 6 0x19414289d102063e62008c003001e025c0088049024609da008c003001e025c0068011009220bc2f984bb00e10046001800f012e280402440038016003c00380110026000c45184c7041a05542268007057a0a441838383063a19bc4128bdb07c20f0c5d084bb07a1000e00180208027004400180070d42228c17b4011801e004c0154003801e17840158003004e012a001c00f000e0074007800711460af4003800f0016178401588a30cea209c82785a31332265c4c585ed09560124221831d000603e4a3d808902560e5a001c2910f4e039c1838831063e0044359832b0005002e02480071146002c20e836d0e66013c011400b801e002c021802a8017003c01680430f4e0af4003803f131e22dc3378123103a0bdc07588270b462584025831d0f0e53442c98505050600d400b82bf0e361ccc01c80511876002c06d80a4805b041400780070002003408c80490246228c15e8307007e22dc51b804b0276198c1598601012d003604a800c8053228c003400f800e228c007401f802600b4024401380320122007c0090092003c148886b0b4e122a007c009009200240098307001e001c00c82f7104e19d426f80d1060e189c00380c70dea018c020831d0232094200cc481000a2802009c19f018d003e00780cf065a0122007c121069a003c00380010cfa00c40928397016e00541838bdb063e0342007c007104e20940188125072e0bdc18e8789146a16b43d1872d08860174a75949d098a108a005c3bd026e10541b44007805e0064030800b000e01dc007808f024a20c4407806f00561e9c2a9832b00d2028c00f8074801f002c040802f00ce001c03b801900c20ce44328803002601cc007812f00d9003e00c80611006002c0408823005e019c2d1800700ee219419c801300e61b7446389ab001e07dc025401380320184401800b0102208c01780670b46001c03b833910ca004ca4982cb0e5612ac05186db139a263c8fc401390760064030880300160204411802f00ce168c00380770672219414e808305921a240008033002616bc03480c109660214051401380160204411800700ee00640308803005e019c19c829d01061a2400082c91076168c432806d0026140c3d080a306e60a34014803b129201a4025934100f201ba019c00b0102208c003807700320184401802f00ce0ce414e80830d12000414d8055026a001c03b829d01060b2414d883b00320184401800b0102208c01780670b460ce44328033006e01b428187a10026028c014803b00d2012c33180530176013201dc8650db61de44e5403780660064030880300160204411802f00ce168c00380770672219404580570c2e130c025871b0e560e6c05184970db61de4a0f90c0805f00c432d802f00da533c00087a7003201840038077024a20c4407832b0aa601bc0518069084201d2017c00b0aa200c4016c65b06260484055805a8033006419d905f00160124189802b8132003200cd05f00320db40244019a0be00ac041801900e61cb40244019800e01dc164801900024834033800b0102417c013804b209e266407e8d3d00d21de40ff80a280570064000920d00ce002c040905f004e012c8278997131619ac2d1846f08a601cc41485ef0091009e90686630a0a164c53a956729a212842379389015d006682f8049000e01dc0ee800b016601a4163905f004a00b40378421067604ec040828f0626099403385a3030e15f40a78df5123e012c3a282e70cc602a4a18400b8b4a002c82f80490c3602c400c400b801600240138001080e0122013c00900de018400580cb00ce001c03b926d129625341e088b7001e28dc025400f8cc654fc53a84930146125c83580688017002c004806e801701b42d2800700ee1174017861b0016020c01d916300c2035c19c800f006e53ec025802b0001003e0058083000e01dc2d2802f0c3600ec8b180612682252c49986010272203c864806d0f42117403380c9004e140c2558e9b09d21574942829700a2162c007804a807701b400580830f4200bc30d845d0b4a001c03b86630cb6012c00c80670192009c280858f00c212ac1569340801700bc30d800700ee002c000803b0c96198c32d804b00ce140450c801900c100ee37a800b0c36203c2d2883d219215d474d8473019221ac13b402f88ba0122003c00705e200c2003c009005e03e4018880f060a01fc003820f00f600ec1c5402f801201bc1a183c5043a196c2d3949f033e0c4c334841f034a191c03480a723920234030800109fa01b43d080dd237e24ac498892118160fcc2b080a3005e0282018c009009100be14b946124ee002493d402b88565464a8740278742038c336806c804b0394066401b9152006a010c2f71146020200ec74901c20af2007c7870cc6142c6958131017250c42a5810b0206026410c4005876620c442782bb004a048c1d982bb0e7a1ccc396884f076220c4407800f008a00740028121056a139c1f3811b01310076081849e800b213c40780b50c1a001404b400f82460ecc15d873d0e661cb442783a91062203c03d865b017a12641078365068a0d1c007801d012a4de445f8599065e015c2f983e1006204b4684401d8246203c4ad800d00421e9c04e811c801f048c407807b06ca213c05e83b305761cf41d882b5001e08ec06a800c801f0ec439e82b50246)) (q (ReplayFast.packedGroup 3 0x1e1c003c2ab14ea50c4ab3830b05a6427c06180c4800b002401880050062001c00480030f4e006406f889b01c6024441885530656016405688050016012c834802507f212fc02f400b8f0e026c19284a6800f22a4001c00900060122002c0190055000e00180050c26011a002c0030c2620c400295568007002c00780070006000405f800d00520af414880110092048c00982b307a6413403d880f00320bdc04f820f060d004e0248123002200a40078003001a0004159804b0c360af400382f700fe04643a44011801e000c04b80110c360122008c003001e025c014800d0f4e002c008807d0b320cbc024882f0656) (q (ReplayFast.packedGroup 2 0xeec40780ed0bba06a40d9813b002a50649c1817e801b029c0024007800a029c00290770012001c0438321064a003400787830f7e04b4372863b00d60122007c50f0f4e21ac23b824f091a030a006c00520ee021c3e08477021a18ec2cc8031101e248c03540078f4e1e1c32e800680171e9c32586530096) (ReplayFast.packedGroup 1 0x90002007c0024001800a196c000800300120014053819f0035000600290770012000c0058007001a284402485a7032a00040ce819f10d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35015 : (runProg 6 (evenMask 217) (s35015,get4 s35015 0) p35015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h88 h91 h106 h112 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2948 57),Z7589,(R u1 Z4 1)⟩,⟨Z723,Z3923,Z723,Z723⟩,⟨(R u78 Z1529 78),Z5346,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2228,Z6410,Z2228,Z2228⟩⟩,⟨⟨(R u68 Z171 68),Z3211,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z914,Z4440,Z914,Z914⟩,⟨Z1644,Z5626,Z1644,Z1644⟩,⟨Z2413,Z6666,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z373 68),Z3467,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨(R u53 Z1879 53),Z5867,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2609,Z6997,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z592 68),Z3686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1377 91),Z5113,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2025,Z6194,Z2025,Z2025⟩,⟨(R u53 Z2763 53),Z7365,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z3001 57),Z7755,(R u65 Z25 65)⟩,⟨Z743,Z4138,Z743,Z743⟩,⟨Z1556,Z5396,Z1556,Z1556⟩,⟨(R u106 Z2282 106),Z6512,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨(R u65 Z214 65),(R u64 Z3271 64),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z970,Z4506,Z970,Z970⟩,⟨(R u106 Z1743 106),Z5679,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2445,Z6790,Z2445,Z2445⟩⟩,⟨⟨Z440,Z3528,Z440,Z440⟩,⟨(R u120 (R u88 Z1215 88) 120),Z4978,(R u120 (R u88 Z1215 88) 120),(R u120 (R u88 Z1215 88) 120)⟩,⟨Z1933,Z6006,Z1933,Z1933⟩,⟨Z2670,Z7074,Z2670,Z2670⟩⟩,⟨⟨Z637,Z3747,Z637,Z637⟩,⟨Z1420,Z5182,Z1420,Z1420⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u53 Z2822 53),Z7416,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3069 64),Z7819,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u48 Z767 48),Z4248,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u91 Z1586 91),Z5519,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2342,Z6558,Z2342,Z2342⟩⟩,⟨⟨Z289,Z3353,Z289,Z289⟩,⟨(R u68 Z1016 68),Z4612,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1802,Z5741,Z1802,Z1802⟩,⟨(R u48 Z2463 48),Z6892,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z514 u27 27),Z3585,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1271 121),Z5010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1968,Z6064,Z1968,Z1968⟩,⟨Z2716,Z7192,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z691 78),Z3800,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1439,Z5233,Z1439,Z1439⟩,⟨(R u106 Z2171 106),Z6312,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7454,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 (R u53 Z3116 53) 57),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u65 Z849 65),Z4312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1609,Z5587,Z1609,Z1609⟩,⟨(R u106 Z2391 106),Z6614,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z330,Z3417,Z330,Z330⟩,⟨Z1093,Z4686,Z1093,Z1093⟩,⟨(R u4 Z1834 4),Z5816,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6928,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z3633,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,Z5055,Z1313,Z1313⟩,⟨Z2003,Z6126,Z2003,Z2003⟩,⟨(R u117 Z2742 117),Z7274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z707,Z3866,Z707,Z707⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z7483,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2955 57),Z7692,(R u1 Z11 1)⟩,⟨Z729,Z4072,Z729,Z729⟩,⟨Z1533,Z5355,Z1533,Z1533⟩,⟨Z2237,Z6422,Z2237,Z2237⟩⟩,⟨⟨Z175,Z3237,Z175,Z175⟩,⟨Z924,Z4452,Z924,Z924⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨Z2417,Z6690,Z2417,Z2417⟩⟩,⟨⟨Z387,Z3472,Z387,Z387⟩,⟨(R u88 Z1157 88),Z4923,(R u88 Z1157 88),(R u88 Z1157 88)⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,Z7005,Z2623,Z2623⟩⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨(R u91 Z1386 91),Z5121,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2029,Z6206,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7385,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3013 57),Z7761,(R u65 Z29 65)⟩,⟨Z747,Z4168,Z747,Z747⟩,⟨Z1563,Z5407,Z1563,Z1563⟩,⟨Z2299,Z6526,Z2299,Z2299⟩⟩,⟨⟨Z228,(R u64 (R u48 Z3280 48) 64),Z228,Z228⟩,⟨(R u4 Z984 4),Z4520,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨(R Z2449 u112 112),Z6834,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3536,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u120 (R u88 Z1221 88) 120),Z4983,(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z1942,Z6020,Z1942,Z1942⟩,⟨(R Z2692 u56 56),Z7128,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u78 Z679 78),Z3763,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1424 91),Z5192,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6266,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7435,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3087,Z7834,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u78 Z785 78),Z4260,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u91 Z1591 91),Z5536,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2347,Z6570,Z2347,Z2347⟩⟩,⟨⟨Z302,Z3372,Z302,Z302⟩,⟨(R u53 Z1038 53),Z4620,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨(R u48 Z2467 48),Z6907,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u91 Z525 91),Z3593,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1279 121),Z5027,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z7196,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3806,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1469,Z5244,Z1469,Z1469⟩,⟨(R u106 Z2176 106),Z6319,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),Z7458,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u121 (R u117 Z3142 117) 121),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z879,Z4398,Z879,Z879⟩,⟨Z1618,Z5595,Z1618,Z1618⟩,⟨Z2401,Z6630,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z335 4),Z3424,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u88 Z1103 88),Z4700,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u68 Z1848 68),Z5830,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2572,Z6936,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z563 4),Z3641,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨Z2008,Z6138,Z2008,Z2008⟩,⟨(R u117 Z2747 117),Z7287,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z711,Z3876,Z711,Z711⟩,⟨Z1502,Z5312,Z1502,Z1502⟩,⟨Z2204,Z6364,Z2204,Z2204⟩,⟨(R u121 Z2936 121),Z7513,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2976 121),Z7733,(R u1 Z15 1)⟩,⟨Z735,Z4114,Z735,Z735⟩,⟨(R u78 Z1540 78),Z5368,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2241,Z6438,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z182 1),(R Z3259 u128 128),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z942 u27 27),Z4462,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1698 65),Z5644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2421,Z6717,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z415 65),Z3495,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u88 Z1163 88),Z4938,(R u88 Z1163 88),(R u88 Z1163 88)⟩,⟨(R u117 Z1913 117),Z5974,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2649,Z7023,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z627 78),Z3730,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),Z5130,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2053 u56 56),Z6218,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2787 117),Z7401,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u91 Z3029 91) 121),Z7782,(R u65 Z33 65)⟩,⟨Z751,Z4188,Z751,Z751⟩,⟨Z1573,Z5417,Z1573,Z1573⟩,⟨Z2319,Z6540,Z2319,Z2319⟩⟩,⟨⟨(R Z254 u14 14),Z3323,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u88 (R u68 Z1002 68) 88),Z4544,(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨Z1787,Z5717,Z1787,Z1787⟩,⟨(R u48 Z2455 48),Z6848,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u78 Z472 78),Z3542,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u120 (R u88 Z1226 88) 120),Z4989,(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z1952,Z6038,Z1952,Z1952⟩,⟨(R u120 Z2699 120),Z7178,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u78 Z683 78),Z3782,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1429 91),Z5206,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2125 121),Z6284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z7442,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3099 u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z792,Z4272,Z792,Z792⟩,⟨Z1595,Z5565,Z1595,Z1595⟩,⟨Z2356,Z6582,Z2356,Z2356⟩⟩,⟨⟨Z307,Z3380,Z307,Z307⟩,⟨(R u117 Z1059 117),Z4640,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,Z5802,Z1817,Z1817⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6913,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z532,Z3603,Z532,Z532⟩,⟨Z1294,Z5034,Z1294,Z1294⟩,⟨Z1977,Z6086,Z1977,Z1977⟩,⟨(R u53 Z2734 53),Z7223,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3830,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1473,Z5263,Z1473,Z1473⟩,⟨(R u106 Z2181 106),Z6328,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2921 57),Z7470,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u64 Z3173 64),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z888,Z4418,Z888,Z888⟩,⟨(R Z1627 u24 24),Z5605,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2405 48),Z6638,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3430,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u88 Z1113 88),Z4708,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u68 Z1857 68),Z5837,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z6941,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z577 68),Z3649,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,Z5077,Z1339,Z1339⟩,⟨Z2012,Z6154,Z2012,Z2012⟩,⟨(R u117 Z2751 117),Z7299,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z715,Z3880,Z715,Z715⟩,⟨Z1509,Z5334,Z1509,Z1509⟩,⟨Z2216,Z6374,Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z7525,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u106 Z2980 106) 121),Z7738,(R u65 Z21 65)⟩,⟨Z739,Z4126,Z739,Z739⟩,⟨(R u78 Z1546 78),Z5388,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u106 Z2270 106),Z6498,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3265 64),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z954 91),Z4484,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1734 u42 42),Z5651,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2441,Z6776,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z428 65),Z3503,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1175,Z4950,Z1175,Z1175⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨Z2665,Z7068,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z632 78),Z3738,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1407,Z5146,Z1407,Z1407⟩,⟨(R u120 Z2066 120),Z6234,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2818 53),Z7406,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3039 121),Z7791,(R u4 (R u1 Z37 1) 4)⟩,⟨Z755,Z4204,Z755,Z755⟩,⟨Z1582,Z5513,Z1582,Z1582⟩,⟨Z2325,Z6548,Z2325,Z2325⟩⟩,⟨⟨(R u78 Z269 78),Z3339,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u68 Z1010 68),Z4552,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,Z5724,Z1793,Z1793⟩,⟨(R u48 Z2459 48),Z6876,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3568,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u57 Z1242 57),Z5003,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨Z2706,Z7182,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z687 78),Z3789,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1433,Z5226,Z1433,Z1433⟩,⟨(R u106 Z2164 106),Z6298,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7448,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3103 u128 128),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u1 Z814 1),Z4296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z5580,Z1599,Z1599⟩,⟨(R u106 Z2380 106),Z6594,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨Z322,Z3386,Z322,Z322⟩,⟨(R u117 Z1067 117),Z4648,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),Z5809,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2476 48),Z6923,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z546,Z3616,Z546,Z546⟩,⟨Z1302,Z5045,Z1302,Z1302⟩,⟨Z1986,Z6110,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z7254,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z703 78),Z3840,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1487,Z5283,Z1487,Z1487⟩,⟨(R u106 Z2185 106),Z6334,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2928 57),Z7476,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3206 u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z901,Z4428,Z901,Z901⟩,⟨(R u88 Z1637 88),Z5619,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u48 Z2409 48),Z6656,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z3446,(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨(R u88 Z1117 88),Z4728,(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨(R u68 Z1863 68),Z5860,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z6986,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z586 68),Z3677,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1372 91),Z5102,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2018,Z6174,Z2018,Z2018⟩,⟨(R u53 Z2759 53),Z7304,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z719,Z3884,Z719,Z719⟩,⟨Z1518,Z5340,Z1518,Z1518⟩,⟨Z2221,Z6386,Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z7536,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2950 57),Z7594,(R u1 Z5 1)⟩,⟨Z724,Z3966,Z724,Z724⟩,⟨Z1530,Z5349,Z1530,Z1530⟩,⟨Z2230,Z6412,Z2230,Z2230⟩⟩,⟨⟨(R u68 Z172 68),(R u64 Z3219 64),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z915,Z4446,Z915,Z915⟩,⟨(R u88 Z1646 88),Z5629,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2414,Z6674,Z2414,Z2414⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),Z3469,(R u88 (R u68 Z377 68) 88),(R u88 (R u68 Z377 68) 88)⟩,⟨(R Z1151 u24 24),Z4908,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u53 Z1885 53),Z5868,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2610,Z6998,Z2610,Z2610⟩⟩,⟨⟨Z599,Z3688,Z599,Z599⟩,⟨(R u91 Z1379 91),Z5114,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2026,Z6196,Z2026,Z2026⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7366,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3002 57),Z7756,(R u65 Z26 65)⟩,⟨Z744,Z4140,Z744,Z744⟩,⟨Z1557,Z5403,Z1557,Z1557⟩,⟨(R u106 Z2284 106),Z6514,(R u106 Z2284 106),(R u106 Z2284 106)⟩⟩,⟨⟨(R u65 Z218 65),(R u64 (R u48 Z3274 48) 64),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z973 4),Z4508,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1746 106),Z5684,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2446,Z6796,Z2446,Z2446⟩⟩,⟨⟨(R Z461 u14 14),Z3530,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z4979,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z1935,Z6010,Z1935,Z1935⟩,⟨Z2680,Z7079,Z2680,Z2680⟩⟩,⟨⟨Z639,Z3756,Z639,Z639⟩,⟨(R u91 Z1421 91),Z5186,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2095 57),Z6258,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7418,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3070 64),Z7823,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 Z768 48),Z4250,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1588,Z5520,Z1588,Z1588⟩,⟨Z2344,Z6560,Z2344,Z2344⟩⟩,⟨⟨Z290,Z3355,Z290,Z290⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨Z1803,Z5745,Z1803,Z1803⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6893,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z515,Z3586,Z515,Z515⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5011,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1970,Z6066,Z1970,Z1970⟩,⟨(R u53 Z2722 53),Z7193,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3801,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1446,Z5234,Z1446,Z1446⟩,⟨(R u106 Z2173 106),Z6314,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7455,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 (R u53 Z3122 53) 57),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u65 Z854 65),Z4370,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1612,Z5589,Z1612,Z1612⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6618,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨Z332,Z3418,Z332,Z332⟩,⟨(R Z1098 u24 24),Z4688,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u4 Z1836 4),Z5823,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z3635,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,Z5056,Z1325,Z1325⟩,⟨Z2004,Z6130,Z2004,Z2004⟩,⟨(R u117 Z2743 117),Z7278,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z708,Z3868,Z708,Z708⟩,⟨Z1499,Z5306,Z1499,Z1499⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z7486,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2973 121),Z7695,(R u1 Z12 1)⟩,⟨Z732,Z4080,Z732,Z732⟩,⟨(R u78 Z1534 78),Z5360,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩⟩,⟨⟨(R u1 Z176 1),Z3256,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z938 u27 27),Z4458,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),Z5640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6694,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z389 1),Z3488,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1158 88),Z4924,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2634,Z7006,Z2634,Z2634⟩⟩,⟨⟨(R Z620 u14 14),Z3719,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1388 91),Z5124,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨(R u117 Z2784 117),Z7389,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3026 121),Z7770,(R u65 Z30 65)⟩,⟨Z748,Z4182,Z748,Z748⟩,⟨Z1567,Z5411,Z1567,Z1567⟩,⟨Z2306,Z6534,Z2306,Z2306⟩⟩,⟨⟨Z244,(R u64 (R u48 Z3283 48) 64),Z244,Z244⟩,⟨(R u4 Z986 4),Z4524,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R Z2450 u112 112),Z6837,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3538,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u88 Z1222 88),Z4985,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z1945,Z6022,Z1945,Z1945⟩,⟨(R u120 Z2693 120),Z7134,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u78 Z680 78),Z3775,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1425 91),Z5194,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6270,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2843 117),Z7436,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3093,Z7837,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z786 78),Z4262,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u91 Z1592 91),Z5540,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2348,Z6574,Z2348,Z2348⟩⟩,⟨⟨Z303,Z3373,Z303,Z303⟩,⟨(R u117 Z1053 117),Z4626,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6908,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z526,Z3594,Z526,Z526⟩,⟨(R u121 Z1280 121),Z5028,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z7197,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3808,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1470,Z5245,Z1470,Z1470⟩,⟨(R u106 Z2177 106),Z6322,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),Z7459,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 (R u117 Z3148 117) 121),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z882,Z4400,Z882,Z882⟩,⟨(R u64 Z1619 64),Z5596,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2402 48),Z6632,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3425,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u88 Z1104 88),Z4702,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u68 Z1851 68),Z5831,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,Z6937,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z564 4),Z3642,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,Z5072,Z1336,Z1336⟩,⟨Z2009,Z6142,Z2009,Z2009⟩,⟨(R u117 Z2748 117),Z7288,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z712,Z3877,Z712,Z712⟩,⟨Z1504,Z5327,Z1504,Z1504⟩,⟨Z2207,Z6366,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7514,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2977 121),Z7735,(R u1 Z17 1)⟩,⟨Z736,Z4116,Z736,Z736⟩,⟨(R u78 Z1542 78),Z5370,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z186 1),(R Z3260 u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z948 91),Z4464,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z6723,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z418 65),Z3498,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 Z1164 88),Z4939,(R u88 Z1164 88),(R u88 Z1164 88)⟩,⟨(R u117 Z1914 117),Z5976,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z7024,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z628 78),Z3733,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),Z5136,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u120 Z2059 120),Z6222,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2788 117),Z7402,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3036 121),Z7783,(R u65 Z34 65)⟩,⟨Z752,Z4192,Z752,Z752⟩,⟨(R Z1574 u27 27),Z5509,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2320,Z6542,Z2320,Z2320⟩⟩,⟨⟨(R u78 Z262 78),Z3327,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1004 68),Z4546,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z5719,Z1788,Z1788⟩,⟨(R u48 Z2456 48),Z6853,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3543,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z4990,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u120 Z2703 120),Z7179,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u78 Z684 78),Z3783,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1430 91),Z5222,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2126 121),Z6286,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),Z7444,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3100 u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u78 Z796 78),Z4280,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u91 Z1596 91),Z5572,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 Z2362 48),Z6588,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R u117 Z1062 117),Z4642,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,Z5804,Z1818,Z1818⟩,⟨(R u48 Z2472 48),Z6914,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u91 Z535 91),Z3611,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨Z1978,Z6090,Z1978,Z1978⟩,⟨(R u53 Z2735 53),Z7243,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z700 78),Z3833,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1474,Z5266,Z1474,Z1474⟩,⟨(R u106 Z2182 106),Z6330,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2922 57),Z7471,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3174 64),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z890,Z4420,Z890,Z890⟩,⟨Z1633,Z5606,Z1633,Z1633⟩,⟨(R u48 Z2406 48),Z6642,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3441,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u88 Z1114 88),Z4722,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u68 Z1859 68),Z5854,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z6942,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z580 68),Z3651,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,Z5085,Z1340,Z1340⟩,⟨Z2013,Z6158,Z2013,Z2013⟩,⟨(R u117 Z2752 117),Z7301,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z716,Z3881,Z716,Z716⟩,⟨Z1511,Z5337,Z1511,Z1511⟩,⟨Z2217,Z6378,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z7531,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2981 121),Z7739,(R u65 Z22 65)⟩,⟨Z740,Z4128,Z740,Z740⟩,⟨Z1548,Z5389,Z1548,Z1548⟩,⟨(R u106 Z2271 106),Z6502,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨(R u65 Z208 65),(R u64 (R u48 Z3267 48) 64),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z958 91),Z4492,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1736 u42 42),Z5652,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2442,Z6779,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z430 65),Z3505,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1181,Z4966,Z1181,Z1181⟩,⟨Z1925,Z5994,Z1925,Z1925⟩,⟨Z2666,Z7071,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z633 78),Z3739,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1415 u27 27),Z5170,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u120 Z2068 120),Z6236,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2819 53),Z7408,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 (R u91 Z3040 91) 121),Z7800,(R u4 (R u1 Z38 1) 4)⟩,⟨Z756,Z4230,Z756,Z756⟩,⟨Z1583,Z5515,Z1583,Z1583⟩,⟨Z2334,Z6550,Z2334,Z2334⟩⟩,⟨⟨(R u78 Z274 78),Z3341,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u68 Z1012 68),Z4592,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6878,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3581,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5004,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨Z2707,Z7184,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z688 78),Z3793,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1435,Z5227,Z1435,Z1435⟩,⟨(R u106 Z2166 106),Z6306,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7449,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3104 u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u65 Z840 65),Z4306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1603,Z5584,Z1603,Z1603⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6602,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨Z327,Z3412,Z327,Z327⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1828 4),Z5810,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6924,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z3619,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,Z5049,Z1305,Z1305⟩,⟨Z1995,Z6112,Z1995,Z1995⟩,⟨(R u117 Z2739 117),Z7259,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z704 78),Z3841,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1495,Z5284,Z1495,Z1495⟩,⟨(R u106 Z2186 106),Z6336,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3207 u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z908,Z4434,Z908,Z908⟩,⟨Z1638,Z5622,Z1638,Z1638⟩,⟨(R u48 Z2410 48),Z6658,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3462,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u88 Z1118 88),Z4730,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u68 Z1864 68),Z5861,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2605,Z6992,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z587 68),Z3682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1373 91),Z5104,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2021,Z6176,Z2021,Z2021⟩,⟨(R u53 Z2760 53),Z7353,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z720,Z3885,Z720,Z720⟩,⟨(R Z1521 u14 14),Z5341,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2222,Z6390,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7549,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2951 57),Z7688,(R u1 Z6 1)⟩,⟨Z725,Z3967,Z725,Z725⟩,⟨Z1531,Z5350,Z1531,Z1531⟩,⟨Z2233,Z6414,Z2233,Z2233⟩⟩,⟨⟨(R u68 Z173 68),(R u64 Z3220 64),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z916,Z4448,Z916,Z916⟩,⟨(R u88 Z1649 88),Z5630,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2415,Z6678,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z378 68),Z3470,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1153 u24 24),Z4919,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2611,Z7002,Z2611,Z2611⟩⟩,⟨⟨Z612,Z3689,Z612,Z612⟩,⟨(R u91 Z1381 91),Z5115,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2027,Z6200,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7367,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3010 57),Z7759,(R u65 Z27 65)⟩,⟨Z745,Z4148,Z745,Z745⟩,⟨Z1561,Z5405,Z1561,Z1561⟩,⟨(R Z2293 u112 112),Z6518,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u65 Z219 65),(R u64 (R u48 Z3276 48) 64),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z978 4),Z4510,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1752 106),Z5685,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2447,Z6797,Z2447,Z2447⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3531,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z4980,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨Z1937,Z6014,Z1937,Z1937⟩,⟨(R Z2689 u56 56),Z7086,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z641,Z3758,Z641,Z641⟩,⟨(R u91 Z1422 91),Z5190,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6260,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7420,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3071 64),Z7827,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z778 48),Z4252,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1589,Z5530,Z1589,Z1589⟩,⟨Z2345,Z6562,Z2345,Z2345⟩⟩,⟨⟨Z291,Z3357,Z291,Z291⟩,⟨(R u53 Z1027 53),Z4616,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1805,Z5746,Z1805,Z1805⟩,⟨(R u48 Z2465 48),Z6901,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z517 u27 27),Z3589,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5021,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z7194,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3803,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1447,Z5235,Z1447,Z1447⟩,⟨(R u106 Z2174 106),Z6316,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u120 Z2906 120) u128 128),Z7456,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3123 53) 57),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z864,Z4372,Z864,Z864⟩,⟨(R u64 Z1613 64),Z5590,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6620,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨Z333,Z3420,Z333,Z333⟩,⟨(R Z1100 u24 24),Z4690,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u4 Z1837 4),Z5826,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6932,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z3637,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,Z5057,Z1326,Z1326⟩,⟨Z2005,Z6132,Z2005,Z2005⟩,⟨(R u117 Z2744 117),Z7280,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z709,Z3873,Z709,Z709⟩,⟨Z1500,Z5310,Z1500,Z1500⟩,⟨Z2196,Z6358,Z2196,Z2196⟩,⟨(R u121 Z2934 121),Z7492,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z2974 121),Z7697,(R u1 Z13 1)⟩,⟨Z733,Z4104,Z733,Z733⟩,⟨(R u78 Z1536 78),Z5361,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2239,Z6430,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z180 1),Z3257,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z940,Z4459,Z940,Z940⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2419,Z6702,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z392 1),Z3489,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1160 88),Z4935,(R u88 Z1160 88),(R u88 Z1160 88)⟩,⟨(R u117 Z1909 117),Z5966,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2635,Z7009,Z2635,Z2635⟩⟩,⟨⟨(R Z621 u14 14),Z3721,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),Z5125,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2031,Z6212,Z2031,Z2031⟩,⟨(R u117 Z2785 117),Z7392,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3027 121),Z7771,(R u65 Z31 65)⟩,⟨Z749,Z4184,Z749,Z749⟩,⟨Z1568,Z5415,Z1568,Z1568⟩,⟨Z2316,Z6536,Z2316,Z2316⟩⟩,⟨⟨(R Z249 u14 14),(R u64 (R Z3286 u56 56) 64),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z990 4),Z4532,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1771,Z5706,Z1771,Z1771⟩,⟨(R Z2451 u112 112),Z6842,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u78 Z467 78),Z3539,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z4986,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R u120 Z2697 120),Z7137,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3778,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1426 91),Z5195,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2121 121),Z6278,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),Z7439,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3094,Z7843,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z787 78),Z4264,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1593,Z5556,Z1593,Z1593⟩,⟨(R u48 Z2350 48),Z6578,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z304,Z3375,Z304,Z304⟩,⟨(R u117 Z1056 117),Z4628,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1815,Z5794,Z1815,Z1815⟩,⟨(R u48 Z2469 48),Z6909,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u91 Z529 91),Z3595,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1288,Z5030,Z1288,Z1288⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z7198,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3809,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1471,Z5246,Z1471,Z1471⟩,⟨(R u106 Z2178 106),Z6324,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2918 57),Z7465,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z3149 117) 121),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z885,Z4414,Z885,Z885⟩,⟨(R u64 Z1622 64),Z5597,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2403 48),Z6634,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3427,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u88 Z1105 88),Z4704,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u68 Z1853 68),Z5835,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2579,Z6938,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z566 4),Z3644,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,Z5074,Z1337,Z1337⟩,⟨Z2010,Z6146,Z2010,Z2010⟩,⟨(R u117 Z2749 117),Z7297,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z713,Z3878,Z713,Z713⟩,⟨Z1505,Z5328,Z1505,Z1505⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z7522,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u106 Z2978 106) 121),Z7736,(R u1 Z18 1)⟩,⟨Z737,Z4118,Z737,Z737⟩,⟨(R u78 Z1543 78),Z5371,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2248 48),Z6494,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3261 u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z950,Z4466,Z950,Z950⟩,⟨Z1706,Z5646,Z1706,Z1706⟩,⟨Z2439,Z6726,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z424 65),Z3500,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1165 88),Z4946,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u117 Z1917 117),Z5978,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2660,Z7031,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z629 78),Z3735,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),Z5142,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2060,Z6224,Z2060,Z2060⟩,⟨(R u117 Z2789 117),Z7403,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3037 121),Z7784,Z35⟩,⟨Z753,Z4198,Z753,Z753⟩,⟨(R u91 Z1580 91),Z5510,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2321,Z6544,Z2321,Z2321⟩⟩,⟨⟨(R u78 Z263 78),Z3331,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1006 68),Z4548,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z5722,Z1789,Z1789⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6860,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u106 Z476 106),Z3563,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u88 Z1229 88),Z4994,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1959,Z6043,Z1959,Z1959⟩,⟨(R u120 Z2704 120),Z7180,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u78 Z685 78),Z3784,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1431,Z5223,Z1431,Z1431⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2848 117),Z7445,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3101 u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z809 u112 112),Z4290,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u91 Z1597 91),Z5575,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2373 u14 14) u42 42),Z6590,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩⟩,⟨⟨Z316,Z3384,Z316,Z316⟩,⟨(R u117 Z1064 117),Z4644,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),Z5805,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6917,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u91 Z538 91),Z3613,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1299,Z5042,Z1299,Z1299⟩,⟨Z1982,Z6094,Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z7248,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3837,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1476,Z5267,Z1476,Z1476⟩,⟨(R u106 Z2183 106),Z6332,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2926 57),Z7474,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3183,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z895,Z4422,Z895,Z895⟩,⟨(R u88 Z1634 88),Z5607,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u48 Z2407 48),Z6646,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3443,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u88 Z1115 88),Z4724,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u68 Z1860 68),Z5855,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,Z6943,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z581 68),Z3671,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1368 91),Z5086,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2014,Z6162,Z2014,Z2014⟩,⟨Z2753,Z7302,Z2753,Z2753⟩⟩,⟨⟨Z717,Z3882,Z717,Z717⟩,⟨Z1513,Z5338,Z1513,Z1513⟩,⟨Z2219,Z6380,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z7533,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u106 Z2982 106) 121),Z7741,(R u65 Z23 65)⟩,⟨Z741,Z4134,Z741,Z741⟩,⟨Z1553,Z5394,Z1553,Z1553⟩,⟨(R u106 Z2272 106),Z6506,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3268 64),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z961 91),Z4496,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1738 u42 42),Z5677,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2443,Z6784,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z431 65),Z3506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u88 Z1210 88),Z4976,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z1929,Z5998,Z1929,Z1929⟩,⟨Z2668,Z7072,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z634 78),Z3741,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1418 u27 27),Z5180,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u120 Z2072 120),Z6238,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2820 53),Z7409,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u91 Z3041 91) 121),Z7805,(R u4 (R u1 Z39 1) 4)⟩,⟨Z758,Z4232,Z758,Z758⟩,⟨(R u91 Z1584 91),Z5516,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2336,Z6552,Z2336,Z2336⟩⟩,⟨⟨Z277,Z3351,Z277,Z277⟩,⟨(R u88 (R u68 Z1013 68) 88),Z4600,(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨Z1797,Z5731,Z1797,Z1797⟩,⟨(R u48 Z2461 48),Z6884,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z493,Z3582,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨(R u120 Z2709 120),Z7185,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u78 Z689 78),Z3794,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1436,Z5229,Z1436,Z1436⟩,⟨(R u106 Z2167 106),Z6308,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 Z2897 120),Z7450,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3105,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u65 Z843 65),Z4308,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z5585,Z1606,Z1606⟩,⟨(R u78 Z2383 78),Z6606,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z328,Z3413,Z328,Z328⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨(R u4 Z1831 4),Z5814,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6925,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z3620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,Z5050,Z1310,Z1310⟩,⟨Z1998,Z6114,Z1998,Z1998⟩,⟨(R u117 Z2740 117),Z7261,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z705,Z3854,Z705,Z705⟩,⟨Z1496,Z5298,Z1496,Z1496⟩,⟨(R u106 Z2187 106),Z6338,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2930 121),Z7480,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3208 u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z911,Z4436,Z911,Z911⟩,⟨(R u88 Z1640 88),Z5623,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u48 Z2411 48),Z6662,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3464,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1127,Z4732,Z1127,Z1127⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨Z2607,Z6994,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z589 68),Z3683,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1374 91),Z5109,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2023,Z6178,Z2023,Z2023⟩,⟨(R u53 Z2761 53),Z7358,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z721,Z3886,Z721,Z721⟩,⟨Z1527,Z5343,Z1527,Z1527⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2953 57),Z7689,(R u1 Z8 1)⟩,⟨Z728,Z4060,Z728,Z728⟩,⟨(R u78 Z1532 78),Z5351,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩⟩,⟨⟨(R u68 Z174 68),(R u64 Z3221 64),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z917,Z4450,Z917,Z917⟩,⟨(R Z1655 u128 128),Z5631,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2416,Z6682,Z2416,Z2416⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),Z3471,(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨(R u88 Z1156 88),Z4920,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z7004,Z2613,Z2613⟩⟩,⟨⟨Z615,Z3691,Z615,Z615⟩,⟨(R u91 Z1384 91),Z5119,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2028,Z6202,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7383,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3011 57),Z7760,(R u65 Z28 65)⟩,⟨Z746,Z4156,Z746,Z746⟩,⟨Z1562,Z5406,Z1562,Z1562⟩,⟨Z2295,Z6522,Z2295,Z2295⟩⟩,⟨⟨Z225,(R u64 Z3277 64),Z225,Z225⟩,⟨(R u4 Z980 4),Z4512,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1755 106),Z5686,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2448 u112 112),Z6801,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z464 u42 42),Z3534,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u88 Z1219 88),Z4982,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z1939,Z6018,Z1939,Z1939⟩,⟨(R Z2691 u56 56),Z7119,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z651,Z3759,Z651,Z651⟩,⟨(R u91 Z1423 91),Z5191,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6262,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7434,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨Z88,Z3072,Z7833,Z88⟩,⟨(R Z779 u14 14),Z4258,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u91 Z1590 91),Z5531,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2346,Z6564,Z2346,Z2346⟩⟩,⟨⟨Z301,Z3359,Z301,Z301⟩,⟨(R u53 Z1032 53),Z4618,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6902,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z519 u27 27),Z3591,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5023,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z7195,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3805,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1450,Z5239,Z1450,Z1450⟩,⟨(R u106 Z2175 106),Z6318,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2914 57),Z7457,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 (R u117 Z3136 117) 121),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z875,Z4380,Z875,Z875⟩,⟨(R u64 Z1616 64),Z5592,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u78 Z2394 78),Z6622,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z334,Z3422,Z334,Z334⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨(R u4 Z1838 4),Z5827,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2560,Z6935,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z561 4),Z3639,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,Z5059,Z1328,Z1328⟩,⟨Z2007,Z6134,Z2007,Z2007⟩,⟨(R u117 Z2745 117),Z7284,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z710,Z3875,Z710,Z710⟩,⟨Z1501,Z5311,Z1501,Z1501⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z7493,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u106 Z2975 106) 121),Z7702,(R u1 Z14 1)⟩,⟨Z734,Z4112,Z734,Z734⟩,⟨(R u78 Z1538 78),Z5367,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2240,Z6434,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z181 1),(R Z3258 u128 128),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z941 u27 27),Z4460,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),Z5642,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,Z6704,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z398 1),Z3493,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 Z1161 88),Z4936,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u117 Z1911 117),Z5970,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2647,Z7018,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z626 78),Z3722,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),Z5126,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u48 Z2032 48),Z6214,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2786 117),Z7400,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3028 121),Z7776,(R u65 Z32 65)⟩,⟨Z750,Z4186,Z750,Z750⟩,⟨Z1569,Z5416,Z1569,Z1569⟩,⟨Z2318,Z6538,Z2318,Z2318⟩⟩,⟨⟨(R Z250 u14 14),Z3319,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z999 68),Z4536,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,Z5707,Z1782,Z1782⟩,⟨(R Z2452 u112 112),Z6845,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u106 Z470 106),Z3540,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z4988,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z1951,Z6034,Z1951,Z1951⟩,⟨(R u120 Z2698 120),Z7173,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u78 Z682 78),Z3780,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1427 91),Z5205,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2123 121),Z6282,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),Z7441,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3098,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z790,Z4268,Z790,Z790⟩,⟨Z1594,Z5564,Z1594,Z1594⟩,⟨(R u48 Z2351 48),Z6580,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z306,Z3376,Z306,Z306⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,Z5795,Z1816,Z1816⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6910,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u91 Z531 91),Z3596,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1293,Z5033,Z1293,Z1293⟩,⟨Z1976,Z6085,Z1976,Z1976⟩,⟨(R u53 Z2732 53),Z7199,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3823,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1472,Z5256,Z1472,Z1472⟩,⟨(R u106 Z2180 106),Z6326,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2920 57),Z7469,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3158,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z887,Z4416,Z887,Z887⟩,⟨(R u64 Z1625 64),Z5602,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2404 48),Z6636,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3428,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z5836,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2580,Z6939,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z574 68),Z3647,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,Z5075,Z1338,Z1338⟩,⟨Z2011,Z6148,Z2011,Z2011⟩,⟨(R u117 Z2750 117),Z7298,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z714,Z3879,Z714,Z714⟩,⟨Z1507,Z5329,Z1507,Z1507⟩,⟨Z2212,Z6372,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z7523,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2979 121),Z7737,(R u65 Z20 65)⟩,⟨Z738,Z4120,Z738,Z738⟩,⟨(R u78 Z1545 78),Z5387,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2266 u42 42),Z6496,(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨(R u65 Z206 65),Z3263,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z952 91),Z4468,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨Z2440,Z6761,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z427 65),Z3501,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1169,Z4949,Z1169,Z1169⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨Z2661,Z7044,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z631 78),Z3737,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R u120 Z2062 120),Z6226,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2817 53),Z7404,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u91 Z3038 91) 121),Z7788,(R u4 (R u1 Z36 1) 4)⟩,⟨Z754,Z4202,Z754,Z754⟩,⟨Z1581,Z5512,Z1581,Z1581⟩,⟨Z2322,Z6546,Z2322,Z2322⟩⟩,⟨⟨(R u78 Z268 78),Z3337,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u88 (R u68 Z1008 68) 88),Z4550,(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1792,Z5723,Z1792,Z1792⟩,⟨(R u48 Z2458 48),Z6871,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3566,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z1961,Z6044,Z1961,Z1961⟩,⟨(R u120 Z2705 120),Z7181,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u78 Z686 78),Z3787,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1432,Z5224,Z1432,Z1432⟩,⟨(R u106 Z2163 106),Z6296,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 Z2891 120),Z7447,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3102,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z811,Z4292,Z811,Z811⟩,⟨(R u91 Z1598 91),Z5579,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u106 Z2379 106),Z6592,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z321,Z3385,Z321,Z321⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1825 4),Z5806,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6922,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z541,Z3614,Z541,Z541⟩,⟨Z1300,Z5044,Z1300,Z1300⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z7253,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3839,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1484,Z5282,Z1484,Z1484⟩,⟨(R u106 Z2184 106),Z6333,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2927 57),Z7475,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3205 u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z899,Z4424,Z899,Z899⟩,⟨Z1635,Z5617,Z1635,Z1635⟩,⟨(R u48 Z2408 48),Z6654,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3445,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u88 Z1116 88),Z4726,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u68 Z1862 68),Z5856,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2601,Z6951,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z583 68),Z3675,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1370 91),Z5087,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨(R u53 Z2758 53),Z7303,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z718,Z3883,Z718,Z718⟩,⟨Z1515,Z5339,Z1515,Z1515⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z7534,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,Z7754,(R u65 Z24 65)⟩,⟨Z742,Z4136,Z742,Z742⟩,⟨Z1555,Z5395,Z1555,Z1555⟩,⟨Z2278,Z6510,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z213 65),(R u64 (R u48 Z3270 48) 64),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z966,Z4504,Z966,Z966⟩,⟨(R u106 Z1740 106),Z5678,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2444,Z6788,Z2444,Z2444⟩⟩,⟨⟨Z436,Z3527,Z436,Z436⟩,⟨(R u120 (R u88 Z1212 88) 120),Z4977,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨Z2669,Z7073,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z635 78),Z3745,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1419 u27 27),Z5181,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2078 u112 112),Z6242,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2821 53),Z7414,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3052,Z7812,(R u68 (R u65 Z62 65) 68)⟩,⟨Z766,Z4246,Z766,Z766⟩,⟨(R u91 Z1585 91),Z5518,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2339,Z6554,Z2339,Z2339⟩⟩,⟨⟨Z281,Z3352,Z281,Z281⟩,⟨(R u88 (R u68 Z1015 68) 88),Z4604,(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨Z1799,Z5740,Z1799,Z1799⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6886,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z500,Z3583,Z500,Z500⟩,⟨(R u121 Z1270 121),Z5007,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨(R u120 Z2710 120),Z7191,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u78 Z690 78),Z3799,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1438,Z5232,Z1438,Z1438⟩,⟨(R u106 Z2169 106),Z6310,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7453,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3110 53) 57),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u65 Z845 65),Z4310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1607,Z5586,Z1607,Z1607⟩,⟨(R u78 Z2384 78),Z6610,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z329,Z3415,Z329,Z329⟩,⟨Z1076,Z4684,Z1076,Z1076⟩,⟨(R u4 Z1833 4),Z5815,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6927,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z3632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,Z5054,Z1311,Z1311⟩,⟨Z2001,Z6118,Z2001,Z2001⟩,⟨(R u117 Z2741 117),Z7262,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z706,Z3861,Z706,Z706⟩,⟨Z1497,Z5301,Z1497,Z1497⟩,⟨(R u106 Z2188 106),Z6340,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2931 121),Z7481,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3209,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z913,Z4438,Z913,Z913⟩,⟨(R u88 Z1643 88),Z5624,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2412,Z6664,Z2412,Z2412⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),Z3465,(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1129,Z4905,Z1129,Z1129⟩,⟨(R u53 Z1874 53),Z5866,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2608,Z6995,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z590 68),Z3684,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),Z5112,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2024,Z6182,Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z7359,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z722,Z3891,Z722,Z722⟩,⟨Z1528,Z5344,Z1528,Z1528⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z7557,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35015 ok35015)
