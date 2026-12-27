import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s32189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 5903651739295679725588) (lf 90117)) (node (lf 11208532131) (lf 1135030260460388448) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1135006070600597556) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714764448) (lf 846753702403866636) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 6789122479731647971354) (lf 7379454317793767374980)) (node (lf 1400875) (lf 981896874993221660) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 1117010363385823290) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811051) (lf 1022413882771505178) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3359103) (lf 8560118003799113007142) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 918828887084285996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 8043744299713359953998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 1044959920468590648) (lf 1728691) (lf 1728691))) (node (node (lf 119857170497674) (lf 442373) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416589985) (lf 138546787287086) (lf 12416589985) (lf 12416589985)) (node (lf 139103322218715) (lf 9150611998930776129622) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 7674539165976971395084) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3457327) (lf 7674566191972782178324) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 16912449541) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758980235) (lf 688182) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076773038304280612) (lf 1022407284896333838) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 24740957921293) (lf 3440987) (lf 8191291202118238208026) (lf 24740957921293)) (node (lf 97318390292645) (lf 119852807913500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 1135043453861691450) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941613) (lf 846764697520144416) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 112159246352412) (lf 8191246182614638837816) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 125358150811726) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549861) (lf 1022438074980466758) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 1026932871938015237) (lf 51131384602653) (lf 51131384602653)) (node (lf 55531042086981) (lf 1035926877187260468) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451415) (lf 125358956118106) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 8191093036038052151308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3227961) (lf 8117396136133673811988) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 963864884028997660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 15435874358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394310) (lf 1022408384810631188) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961448974183116652550) (lf 3359079) (lf 7674674284960909033504) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1026940568519524380) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 1135019264605585484) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 1022425978070679588) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 94566925844524) (lf 8117504248913009967172) (lf 963853893275631750)) (node (lf 16711622809) (lf 9150548925446248644652) (lf 16711622809) (lf 16711622809)) (node (lf 104576584816600607743361050) (lf 1135024762163740756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 1044959922884509788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319055) (lf 123154362794068) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 927840484922605620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690051161) (lf 136354475212896) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244301) (lf 8191237151226128269324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 3342661) (lf 8560280123490093989908) (lf 335897)) (node (lf 3825541157) (lf 12080021532) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1117004865827602490) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 1022401787874983958) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 3424627) (lf 8117540257918819696672) (lf 5436219409)) (node (lf 3557187619) (lf 16912449564) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 1022420481317765168) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 98959939239941) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 11543756844) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605909) (lf 126452293746772) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933528) (lf 6789068428839538032652) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 53328528777233) (lf 1117010364392734806) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528773) (lf 119858847760436) (lf 4899528773) (lf 4899528773)) (node (lf 6510288977) (lf 9298276032309361573990) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 7969714093854136991758) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 6936669407425293664276) (lf 155659)) (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 138546787074102) (lf 15638143177) (lf 15638143177)) (node (lf 1859683) (lf 1022425976460066828) (lf 1859683) (lf 1859683))) (node (node (lf 1812062219) (lf 3473749) (lf 8117288053041151606810) (lf 1812062219)) (node (lf 11611234467) (lf 13690830876) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 1135026961187029050) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941731) (lf 1022424877887946778) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3473791) (lf 8117396151526836600880) (lf 14161191059)) (node (lf 103916265447589) (lf 11543167020) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 117661569302606) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 972880880249536572) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521691) (lf 5637619717) (lf 51129505521691) (lf 51129505521691)) (node (lf 97322144410151951708749891) (lf 14630469678) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 138553499295962) (lf 9150621006130030886998) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548160517701820) (lf 8559982881516640485388) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3309873) (lf 8560009907512451268628) (lf 1597579)) (node (lf 125906229436579) (lf 1032197) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 14362001462) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229124) (lf 1022420479036063758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 6936714450018637217824) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 688156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 7896134317226884448332) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389501005) (lf 1022425977802244128) (lf 8389501005) (lf 8389501005))) (node (node (lf 83572884127876) (lf 117656804573212) (lf 8191327247407931654200) (lf 83572884127876)) (node (lf 1515577) (lf 9150503889449974857772) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570696) (lf 9150621001731984375886) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 1022435876628267088) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384569869) (lf 1135019265344110668) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943860034904068) (lf 918833285130829876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195735) (lf 1035947769519194202) (lf 123710025195735) (lf 123710025195735)) (node (lf 3416479) (lf 7674638245168773726220) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3391803) (lf 7969840197942238478356) (lf 581639)) (node (lf 127004935774371) (lf 94566456066076) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 16912449590) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 846758100450377748) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3506535) (lf 7231970441589584003104) (lf 13892706443)) (node (lf 26941189365801) (lf 119855223881756) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 117661435084876) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410071) (lf 918828887084204037) (lf 8117540284307098763344) (lf 3825410071)) (node (lf 11585104750433446215706) (lf 9150566939844758159404) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733373595) (lf 14630469716) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121032793) (lf 6051171644292049518604) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269911) (lf 136347495596037) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 9298086853637220974644) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690018385) (lf 1135030259856408672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 5903624714399380570126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3293511) (lf 6493974572352735019030) (lf 1384583)) (node (lf 7046897705) (lf 442396) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 1135020364117164090) (lf 52232238784527) (lf 52232238784527)) (node (lf 1049465172316979368) (lf 1022413882503069718) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715085) (lf 3252619) (lf 6789194542823244169252) (lf 10805715085)) (node (lf 12148170899) (lf 138546921832476) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 136353133035596) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 1022435874480783408) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1008905279020367877) (lf 14563942553) (lf 14563942553)) (node (lf 16980091053) (lf 12080021550) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605853) (lf 1135043453861691476) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531562716496056) (lf 7969660049559096819724) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297089471455658000) (lf 1026940568519524357) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5436416069) (lf 9298167918430513791028) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212121) (lf 16644030584) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 7305658328797149446158) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8191048004439824875540) (lf 548883)) (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107537483) (lf 963882476215304246) (lf 6107537483) (lf 6107537483)) (node (lf 811043) (lf 1022438071088152588) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3490135) (lf 8117315074638915878938) (lf 13624254603)) (node (lf 33538393350181) (lf 113255335444508) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632368042000) (lf 1135030259721961530) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056431) (lf 1022438072027676698) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 1105925) (lf 8191201142220318539824) (lf 12013756563)) (node (lf 103915996881045) (lf 927836086473277484) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 8265123242996786741326) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566549) (lf 1022425980218163268) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 1089594) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 123153758814254) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 14362329174) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 6936696424625011425292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 6936723450620822208532) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1135043453861691397) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140421) (lf 14630469686) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892455) (lf 1022435872199081998) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3342687) (lf 6936723457217891975200) (lf 112711552835723)) (node (lf 130304812884133) (lf 981902372551442460) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 9150512914241415659596) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 1130524463487221792) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 125353386082332) (lf 8191237177614407335996) (lf 1237015)) (node (lf 11511308765289750265880) (lf 113261241024556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 9298276019115222040654) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800679) (lf 1044959922079203408) (lf 8523800679) (lf 8523800679))) (node (node (lf 85837127663781805736230924) (lf 1117005965339246597) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 12080070708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321431) (lf 9298276025712291807322) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 8117396131735627300876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7305793440084505690132) (lf 1630343)) (node (lf 126455112851590) (lf 98959939239964) (lf 126455112851590) (lf 126455112851590)) (node (lf 121509793800333) (lf 138546921832502) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 1022425976996937748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731791) (lf 3441003) (lf 8191201133424225517600) (lf 2214731791)) (node (lf 1369121227842846736) (lf 15301640220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974708232082422267924) (lf 119860458373196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 1022424878693253158) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 1008900880973791237) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 9298167914032467279916) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 15033172052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 113643491687329514818043960) (lf 7969633027961332547596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1826971) (lf 1008923973335646294) (lf 1826971) (lf 1826971)) (node (lf 127008023044291) (lf 1026919677798547508) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332689952801) (lf 1035953267077333092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 6124994650483552600078) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384581) (lf 3375437) (lf 6936723451720333836310) (lf 1384581)) (node (lf 15637749927) (lf 113254932627484) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 688186) (lf 122609573945543) (lf 122609573945543)) (node (lf 909421) (lf 1022431474689376278) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3219847) (lf 8117396144929766834212) (lf 14027071633)) (node (lf 33538661834773) (lf 94566456082476) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415303) (lf 1117004866230616140) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 846777891659677752) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 12080021509) (lf 32437539397651) (lf 32437539397651)) (node (lf 1548465) (lf 113254932627502) (lf 1548465) (lf 1548465)) (node (lf 68725987057741) (lf 8412697199984778100822) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 5903633720499123699724) (lf 1007707) (lf 1007707))) (node (node (lf 15100813465) (lf 14630838362) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 1026919679543509044) (lf 7047094345) (lf 7047094345)) (node (lf 123710025179297) (lf 1022398488668962828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 8117504219226196017166) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 6789122476433113088020) (lf 1204357)) (node (lf 55528894341157) (lf 126452293746693) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1135019264605519926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859747) (lf 1022398488803180558) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7231970438291049119770) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 13825064988) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 15435874362) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859755) (lf 1022407286104293408) (lf 1859755) (lf 1859755))) (node (node (lf 46731190509587) (lf 98959536390151) (lf 8560226095687728234544) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 1116987273641410604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 9298140911126400680014) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852433461) (lf 1022439174357893188) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477269) (lf 112155823800325) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412128323) (lf 1032238) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690001999) (lf 123159932829786) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389599329) (lf 8117288045344570212364) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 565253) (lf 3473719) (lf 8191147083631627206676) (lf 565253)) (node (lf 8412526040113556504708) (lf 94561892663324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 1135030259721961526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563297027211302) (lf 1022399588717477908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891447050372) (lf 3424613) (lf 7674638256163890004000) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 14362001436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1026932871938080844) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 1022413883442593828) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238889312262) (lf 1105948) (lf 8117540273311982485564) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 1116987273641623596) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 1026938369496236116) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798647) (lf 1022439175700070488) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595739) (lf 117653516222469) (lf 14966595739) (lf 14966595739)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 125359358771296) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 8191201122429109239820) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598021) (lf 3178821) (lf 8191291198819703324692) (lf 598021)) (node (lf 3288670247) (lf 981883680853491740) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 981896874993221690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835916005) (lf 1022438071625023508) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 3285391) (lf 7674737335355692335136) (lf 3288473613)) (node (lf 97318323159184) (lf 15435874332) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 123158993305676) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1022438072832983078) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 376837) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 9298194935630231552044) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555817037) (lf 1135032458745249876) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238745) (lf 5903624713299868942348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1826959) (lf 14362001413) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 98964502904884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332555800609) (lf 1135032458879664228) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 7231817309306648477710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3457359) (lf 8117504223624242528278) (lf 1646737)) (node (lf 12416589993) (lf 475164) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297862) (lf 981902372551442490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 892971) (lf 1044959918186889238) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3441021) (lf 8191201135623248773156) (lf 1543675923)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1026933971449708622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 1022431476971077688) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 125351036895237) (lf 50031738707979) (lf 50031738707979)) (node (lf 1450145) (lf 1008919572671741998) (lf 1450145) (lf 1450145)) (node (lf 51132995575837) (lf 8412724221582542372950) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 6125012663782550487052) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 1035951068658057312) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 136351522422836) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 1022407284762116108) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 6789077440436839301140) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 6125012668180596998164) (lf 286725)) (node (lf 12013838499) (lf 1035953267547095140) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 117653516009526) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976714698912) (lf 1022420478901846028) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1138699) (lf 3375445) (lf 6936696432321592819738) (lf 1138699)) (node (lf 3154485291) (lf 1008918473160097820) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092016033906830) (lf 117656200593466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 614443) (lf 1022418280818081818) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 3383707) (lf 8117414160427787976742) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 94563637575724) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 8265105228598277226574) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 1022424880169648188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 1089590) (lf 18143888236565) (lf 18143888236565)) (node (lf 103366442483872) (lf 14362001454) (lf 103366442483872) (lf 103366442483872)) (node (lf 139103053766861) (lf 9298185951520720978006) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054703836) (lf 7969687071156861091852) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597575) (lf 3522863) (lf 7969714097152671875092) (lf 1597575)) (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893198019) (lf 138546787287094) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076771388835266596) (lf 1022408384407977998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42333143965709) (lf 3473755) (lf 8191345245313766752282) (lf 42333143965709)) (node (lf 103915460059301) (lf 123151745450012) (lf 103915460059301) (lf 103915460059301)) (node (lf 8265082710607389065360) (lf 136347898544186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389501029) (lf 1022420480244023328) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 5637373957) (lf 7969930289725995352120) (lf 83418980840614172431630340)) (node (lf 11437512781245968695334) (lf 8043699245025388494892) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 136903762043033) (lf 9150611994532729618510) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549813) (lf 1022439174492110918) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 13690830853) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926090784102505085681668) (lf 12080037940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 9298185953719744233562) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 6936723446222775697420) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3277113) (lf 8191183112428646236180) (lf 122887)) (node (lf 88859811084653856798556166) (lf 981879282806915100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 1117019159478976566) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 1022413882368851988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593089371192508422) (lf 3408231) (lf 7969822190140798730272) (lf 9961593089371192508422)) (node (lf 11142328842871013457958) (lf 1035947767908483100) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 51133264076869) (lf 112158642438220) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927727) (lf 1022431475628900388) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 810742494416699397) (lf 8117540277710028996676) (lf 1253401)) (node (lf 1116994424494424216) (lf 9298122878036193493036) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825607806998102042) (lf 117656200593492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 1044959923018727518) (lf 2039929) (lf 2039929))) (node (node (lf 14966595727) (lf 125351037140997) (lf 14966595727) (lf 14966595727)) (node (lf 98531217785703672605851654) (lf 7896134304032744914996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690051153) (lf 138553498501216) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260685) (lf 8191291194421656813580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 5903651740395191353366) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 98964502642716) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 112158642372666) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835899561) (lf 1022405086409916438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956877) (lf 3473779) (lf 8191327234213792120864) (lf 9731956877)) (node (lf 3959873587) (lf 1032220) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1026932873683042380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 1022424879364341808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 918833285130780677) (lf 12416393365) (lf 12416393365)) (node (lf 68723570745373) (lf 1116987274044571692) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 16643981396) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 6936642381429482881036) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297054836503805968) (lf 1135024762163740677) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416071) (lf 9150566944242804670516) (lf 5436416071) (lf 5436416071)) (node (lf 53332287299617) (lf 1117019159881777254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8117288046444081840142) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 7674539170375017906196) (lf 286731)) (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 8456192054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 827491) (lf 1022431474018287628) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3490133) (lf 8191075029336124031002) (lf 9597722763)) (node (lf 11611234443) (lf 1117004865827602460) (lf 11611234443) (lf 11611234443)) (node (lf 101553310987325458780586000) (lf 119855223881786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941707) (lf 1022425977399590938) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3506559) (lf 8191183127821809025072) (lf 10403111059)) (node (lf 103916265447573) (lf 1135001672419295276) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 9150548944137946316878) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131093) (lf 1022435875286089788) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944730714125) (lf 119852807700485) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1135026961187029038) (lf 13356277955) (lf 13356277955)) (node (lf 1135030266232520908) (lf 9298194958719975735382) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 6125039685380314759180) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3375413) (lf 6936714443421567451156) (lf 1335443)) (node (lf 99517413531813) (lf 1089662) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504331) (lf 1117010363385823286) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229092) (lf 1022424877082640398) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 7231862355198526914592) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 136347495596060) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 8043708269816829296716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389500973) (lf 1022431475360464928) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 119852807454725) (lf 8191345261806441168952) (lf 810731505810817156)) (node (lf 66524279136309) (lf 918828890439909420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 136353267253326) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 1022438075651555408) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 1026933971449659397) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 963869282075623476) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195727) (lf 136354072559706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3449251) (lf 8117360102938608271372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3440955) (lf 8117414150532183326740) (lf 1171591)) (node (lf 92370185240710) (lf 376860) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 1032246) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500755045) (lf 1022420479438716948) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927820697673220230) (lf 3539303) (lf 7674692299359418548256) (lf 927820697673220230)) (node (lf 26941189365777) (lf 15033171996) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632900) (lf 9150548943038434689100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 1022413883576811558) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893719) (lf 94563637493765) (lf 8191327260602071187536) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 9298140892434703007788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 1135026961187029076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121032761) (lf 6493893502061884063756) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966546583) (lf 138547525812308) (lf 14966546583) (lf 14966546583)) (node (lf 127008023060679) (lf 927840487741177908) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338137) (lf 126459138850916) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 7231790287708884205582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3342663) (lf 6789122477532624715798) (lf 1646727)) (node (lf 11342766245) (lf 138546787041308) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 117653516222522) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 1022418280549646358) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456909) (lf 3408249) (lf 8117360116132747804708) (lf 11879456909)) (node (lf 98968060313746) (lf 981879282806931500) (lf 98968060313746) (lf 98968060313746)) (node (lf 119311441748119) (lf 138552156323916) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 1022438073504071728) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1026919677798285317) (lf 14564139161) (lf 14564139161)) (node (lf 139100905971885) (lf 1135006070465789998) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767885) (lf 136347898544212) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121530463204868280) (lf 8117234002149041668108) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297089471455625232) (lf 14630469637) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 8486529193584326639668) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212113) (lf 16912466044) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 7674638246268285353998) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 8559982885914686996500) (lf 548899)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996939) (lf 1035940071326974006) (lf 5167996939) (lf 5167996939)) (node (lf 1876195) (lf 999876089734742028) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3178841) (lf 8117360110635189665818) (lf 10403045515)) (node (lf 26941055082509) (lf 963883575726948380) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 123153758814266) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958091) (lf 1130524463084568602) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 94560953008133) (lf 7674728336952530599984) (lf 14161240211)) (node (lf 134702322458773) (lf 981879282807029804) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865689) (lf 8412697195586731589710) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566517) (lf 1022431477776384068) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 475143) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161600707) (lf 15435874350) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 1117010363788755030) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849849) (lf 7231844329804901122060) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 106501) (lf 3522869) (lf 8117315071340380995604) (lf 106501)) (node (lf 6641602578041397330052) (lf 136347898544133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 1135026961187029046) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 1022438071222370318) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3514795) (lf 8117315077937450762272) (lf 112711552868493)) (node (lf 130304812884109) (lf 1008923970718318620) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933443) (lf 963882476215369804) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 1022439171941974048) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632912558071889926) (lf 126452897726492) (lf 7969930291925018607676) (lf 10256632912558071889926)) (node (lf 11511308765289616048152) (lf 963864884029325356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454455960) (lf 1117005965742243918) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800663) (lf 990910671921840216) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797015) (lf 1117005965339246599) (lf 10805797015) (lf 10805797015)) (node (lf 1026930679425286276) (lf 98964502691892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101321423) (lf 1117012562812010586) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 7231970430594467725324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3350935) (lf 8117450179329202356244) (lf 139271)) (node (lf 126455045701766) (lf 918833285130780700) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306960629901) (lf 927853678659469370) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751456828358694338600) (lf 1022431474555158548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3457387) (lf 8560136014899087638560) (lf 3288473615)) (node (lf 1369121227708629008) (lf 1117018059967332380) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726246480931749908) (lf 9298140910026889052236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 1022425978204897318) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 1026915279751708677) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 1008900882987483180) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956382669815962) (lf 1135030259721961556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 8117206980551277395980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237135) (lf 1026938369496236037) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 12080283700) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338081) (lf 136354743648356) (lf 6510338081) (lf 6510338081)) (node (lf 3178773) (lf 6936651389728249266190) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3440973) (lf 8117396137233185439766) (lf 1646725)) (node (lf 11879653541) (lf 5637619740) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 136347495596090) (lf 131405666967751) (lf 131405666967751)) (node (lf 893027) (lf 1022435872735952918) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3375485) (lf 8191183121224739258404) (lf 14027202705)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1135019264740130892) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 1022420481854636088) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 12080685108) (lf 50029725442067) (lf 50029725442067)) (node (lf 1548449) (lf 475182) (lf 1548449) (lf 1548449)) (node (lf 53332555702301) (lf 119861129461846) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007675) (lf 6936651388628737638412) (lf 1007675) (lf 1007675))) (node (node (lf 1319057) (lf 1117012562409111557) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 126455917625396) (lf 7047159881) (lf 7047159881)) (node (lf 123710025113761) (lf 1022399588180606988) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 8117540248023215046670) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 6936696429023057936404) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 126452763705446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 112158642372662) (lf 13893214411) (lf 13893214411)) (node (lf 1876069) (lf 1022399588314824718) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3342681) (lf 8117414153830718210074) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1135020364117164060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573265) (lf 16643981370) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056395) (lf 1022408385615937568) (lf 2056395) (lf 2056395))) (node (node (lf 46731190542357) (lf 9060139036) (lf 8191345257408394657840) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 94566456180780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 981897976920883278) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980582645) (lf 1044959921273897028) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521685) (lf 963882476215304197) (lf 51129505521685) (lf 51129505521685)) (node (lf 55530505150531) (lf 136347898544174) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825498701911) (lf 9298167939321234718810) (lf 69825498701911) (lf 69825498701911)) (node (lf 211114555015264) (lf 8191075021639542636556) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1155205) (lf 3522871) (lf 8560081965106489327636) (lf 1155205)) (node (lf 8412526040113757855876) (lf 918828887084204060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100344237589254090412032012) (lf 1035953265466703926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777095) (lf 1022401787740766228) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828891648401540) (lf 3457381) (lf 8117360113933724549152) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 1135024762163740700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1035940071327039564) (lf 14430134467) (lf 14430134467)) (node (lf 1135037413527748780) (lf 1022418281489170468) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118207768879251) (lf 136347495137285) (lf 8191327249606954909756) (lf 118207768879251)) (node (lf 136901614280873) (lf 94566456393772) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825608357357961290) (lf 1035945568885194836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 999917872787210328) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764239) (lf 119852807913477) (lf 10805764239) (lf 10805764239)) (node (lf 56629748359235) (lf 8412634130898297126964) (lf 56629748359235) (lf 56629748359235)) (node (lf 14967038159) (lf 9298185957018279116896) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 8560136003903971360780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3195205) (lf 8117540251321749930004) (lf 204817)) (node (lf 3825541159) (lf 1008905279020367900) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 1008918473160097850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608659657) (lf 1130524462681915412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5435957261) (lf 3482023) (lf 7969930276531855818784) (lf 5435957261)) (node (lf 1466419) (lf 1135033558256893980) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9298167931624653324364) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1022439172344627238) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1089582) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 1035922480751755308) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 125352782102612) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 6051198665889813790732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999887088542466190) (lf 14362386518) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466157489772093574) (lf 117659824472116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510321745) (lf 136354877866086) (lf 6510321745) (lf 6510321745)) (node (lf 3293461) (lf 8117261024846317568014) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3178833) (lf 8191345243114743496726) (lf 1384601)) (node (lf 15637815465) (lf 8456192028) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 1008923970718318650) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909387) (lf 1022405086678351898) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3473789) (lf 8117450188125295378468) (lf 1812111379)) (node (lf 33538661720085) (lf 9297969755648862617644) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 13825114190) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 1022435875017654328) (lf 2056371) (lf 2056371))) (node (node (lf 10404368996933625331722) (lf 125353251864630) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685090993) (lf 1135020364117164078) (lf 12685090993) (lf 12685090993)) (node (lf 68725718556701) (lf 123159664394326) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389369917) (lf 6493947545257412608012) (lf 8389369917) (lf 8389369917))) (node (node (lf 1335331) (lf 15033171973) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 138550545711156) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 1022408384273760268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 6936651393026784149524) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 6493947549655459119124) (lf 90119)) (node (lf 12013854883) (lf 1035953267681312868) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 125351036928054) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976446263456) (lf 1130506869958737932) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1006739467) (lf 3391829) (lf 7674566195271317061658) (lf 1006739467)) (node (lf 3959791659) (lf 1026932871938015260) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 1008926169741606970) (lf 1712209) (lf 1712209)) (node (lf 109412288176133264657432618) (lf 846761398985261082) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3408255) (lf 8117504232420335550502) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 963864884029079596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 8412679181188222074958) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1022425979681292348) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 138547525812278) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1135024762163740718) (lf 1597507) (lf 1597507)) (node (lf 139103322218701) (lf 1026938371241181270) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703804) (lf 8117261023746805940236) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3244337) (lf 8117288049742616723476) (lf 1204363)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698537163) (lf 8456405046) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644005) (lf 1022413881966198798) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42334217805837) (lf 3490139) (lf 6125057710773940551712) (lf 42334217805837)) (node (lf 103915460059277) (lf 125351037141020) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 138546921832506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693645) (lf 1130506871300915232) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980840616371656237060) (lf 9060384796) (lf 8117504242315940200504) (lf 83418980840616371656237060)) (node (lf 11437512781245968695318) (lf 8486421102795223040044) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 136904298930377) (lf 9298185947122674466894) (lf 136904298930377) (lf 136904298930377)) (node (lf 16443547829) (lf 1044959921408114758) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 13691297868) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 1135006070465806388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364418639) (lf 126458467762266) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293443) (lf 8117315066942334484492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3309881) (lf 7231970434992514236436) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1008900880973791260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 1135033558256894006) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076843046387410583718) (lf 828743701940862996) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 8117396142730743578656) (lf 9961593105863934074886)) (node (lf 11142328842320922066958) (lf 14630469660) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51133264076821) (lf 8043744298613848326220) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735119) (lf 1022435873675477028) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 94561892663301) (lf 8560280149878373056580) (lf 1677910037)) (node (lf 11585104750433446281258) (lf 963864886713696300) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 1008926169741606996) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147497) (lf 5460875833932270125068) (lf 8121147497) (lf 8121147497))) (node (node (lf 1826977) (lf 688133) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 8043708256622689763380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338141) (lf 15033417824) (lf 6510338141) (lf 6510338141)) (node (lf 3326221) (lf 8191345237617185357836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3211591) (lf 7305604289999667413014) (lf 1187975)) (node (lf 3825606697) (lf 117653515976732) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 963883575726948410) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129425608) (lf 1022407285433204758) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456911) (lf 3506547) (lf 8191345248612301635616) (lf 11879456911)) (node (lf 3959840803) (lf 1135043453861691420) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 126457528238156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1022425978875985968) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 98961684070405) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 1135001672554086444) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605901) (lf 16912449620) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521802424) (lf 7231790286609372577804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10625756950164750401552) (lf 1135024762902249558) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 981883683269722164) (lf 5973286983) (lf 5973286983)) (node (lf 6510288929) (lf 1135033558391292006) (lf 6510288929) (lf 6510288929)) (node (lf 3277079) (lf 6936714440123032567822) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 7969687075554907602964) (lf 548875)) (node (lf 29140078338083) (lf 15301927012) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302231115) (lf 927853678659469366) (lf 5302231115) (lf 5302231115)) (node (lf 843875) (lf 972854491970469900) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3408215) (lf 8560009910810986151962) (lf 10403029131)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 1026943867054456890) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941675) (lf 1022431474957811738) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3539327) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 101716973625493) (lf 94566456148012) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 9298122896727891165262) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 1022438074309378108) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 125351036928005) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624713411) (lf 119855223881774) (lf 13624713411) (lf 13624713411)) (node (lf 138553297944780) (lf 136353804124246) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523800671) (lf 6493974566855176880140) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1597587) (lf 3424565) (lf 7231862348601457147924) (lf 1597587)) (node (lf 125905692598437) (lf 1032199) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1135024762163740726) (lf 1679437) (lf 1679437)) (node (lf 9003056068993060733092) (lf 1022425976594284558) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000834017453136398098436) (lf 3277151) (lf 7305649331493499338784) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 138546787287068) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 8265069198701746569292) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 1022435873407041568) (lf 7315497005) (lf 7315497005))) (node (node (lf 98966046916740) (lf 119855693643804) (lf 8560289150480558047288) (lf 98966046916740)) (node (lf 11511025036863824265240) (lf 927836086876094508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570648) (lf 138552290541646) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 999913473130086480) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 13825064965) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 981883680853540916) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321435) (lf 138553095848026) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 8191147079233580695564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3473723) (lf 8191201126827155750932) (lf 1237127)) (node (lf 1035920284480454790) (lf 8456093724) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1135043453861691446) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498697) (lf 1130506870495608852) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3309929) (lf 7969840204539308245024) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1135030259721961500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762089264516544363790356) (lf 8265123241897275113548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040902862) (lf 1022418281623388198) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214797333) (lf 981879282806915077) (lf 8191345279398627213400) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 981879285223211052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675162) (lf 119855223881812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8120901689) (lf 6936615359831718608908) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269903) (lf 981902372551442437) (lf 1269903) (lf 1269903)) (node (lf 118211393151171) (lf 981883680853753908) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690018337) (lf 9150621013826612281444) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260687) (lf 7969660050658608447502) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3375433) (lf 6936696430122569564182) (lf 1187973)) (node (lf 11879653543) (lf 8456159260) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 123151745450042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117020816129196200) (lf 1022424877619511318) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14026940557) (lf 3449251) (lf 8191147092427720228900) (lf 14026940557)) (node (lf 1482805) (lf 11543101484) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 13691240524) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 1022439173015715888) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1026919680013271092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150149804) (lf 442414) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057749) (lf 138546921832532) (lf 68725987057749) (lf 68725987057749)) (node (lf 1024123) (lf 8191020978444014092300) (lf 1024123) (lf 1024123))) (node (node (lf 10625756950164750401552) (lf 14630821978) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 125356405981236) (lf 7047028805) (lf 7047028805)) (node (lf 123710025212065) (lf 124807724097604) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 8191183109130111352846) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 6125039689778361270292) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107553867) (lf 13690830902) (lf 6107553867) (lf 6107553867)) (node (lf 1892579) (lf 1022439170599796748) (lf 1892579) (lf 1892579))) (node (node (lf 11476885643) (lf 3211609) (lf 8117396139432208695322) (lf 11476885643)) (node (lf 33538393350157) (lf 981897974504865820) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573325) (lf 15301640250) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958059) (lf 1022439171539320858) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 9060073500) (lf 8560172052492199690288) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1008900880973905964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 119860592590926) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 1022435875822960708) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569883) (lf 1105978) (lf 51131384569883) (lf 51131384569883)) (node (lf 8338874188302428700867) (lf 16643981358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034767) (lf 1135024762298269782) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523849825) (lf 7674566187574735667212) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 172037) (lf 3408183) (lf 6936768486617095995412) (lf 172037)) (node (lf 8412490009117514285188) (lf 810742494416699420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140365) (lf 1026943867054456886) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798918) (lf 1022439170734014478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3375461) (lf 6936768493214165762080) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 1026938369496236060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 981896874993287244) (lf 5704933395) (lf 5704933395)) (node (lf 16980484301) (lf 1044959918857977888) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777027746147745798) (lf 229381) (lf 8117504244514963456060) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 981879282807242796) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 981902372551442516) (lf 1794139) (lf 1794139)) (node (lf 8523800631) (lf 1022438076188426328) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797007) (lf 1135020364855738446) (lf 10805797007) (lf 10805797007)) (node (lf 1026932878448541828) (lf 918833285667848244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 122610245099727) (lf 1135026961321525338) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211529) (lf 7969840193544191967244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139269) (lf 3547567) (lf 8191237155624174780436) (lf 139269)) (node (lf 1384489) (lf 927840484519739420) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 112155823800378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196222757367775272) (lf 972858890016981012) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5435957263) (lf 3506539) (lf 7305793446681575456800) (lf 5435957263)) (node (lf 11879686313) (lf 1135032458745249820) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 981896877409255500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 1022431475763118118) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 11543814188) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 125355869110316) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 123153758814292) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 5534689831825006821388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966513807) (lf 1026938371845161046) (lf 14966513807) (lf 14966513807)) (node (lf 7896134315035445444742) (lf 1116991671688134708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332555800657) (lf 138553766936676) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 7305586271203111387150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3457357) (lf 8117414151631694954518) (lf 1253521)) (node (lf 12416524453) (lf 119852807700508) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 138546787287098) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007725) (lf 1022438071759241238) (lf 1007725) (lf 1007725))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 8560118002699601379364) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 8043591158634331406380) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 963883575726997582) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 1022424879901212728) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397643) (lf 1116991671687872517) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515697) (lf 1135019264605519918) (lf 1515697) (lf 1515697)) (node (lf 68725987057693) (lf 9150566962934502342742) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072827) (lf 8117243009348296425484) (lf 2072827) (lf 2072827))) (node (node (lf 15100813457) (lf 1135026961925505114) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527527676485877828) (lf 9298194940028278063156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 123709890961617) (lf 1022401787203895308) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 8191345238716696985614) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 7231844334202947633172) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 126452293746695) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 13825065014) (lf 13758980291) (lf 13758980291)) (node (lf 57731139018789) (lf 1022401787338113038) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 24740957888523) (lf 3359067) (lf 8191201130125690634266) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 113258154016796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 16912449594) (lf 123709085556937) (lf 123709085556937)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147))) (node (node (lf 46732801187861) (lf 3892543493) (lf 8117414170323392626744) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7600977387255553949740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 8412724217184495861838) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 1022431477910601798) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477261) (lf 981896874993221637) (lf 33537319477261) (lf 33537319477261)) (node (lf 46734412161093) (lf 138546921832494) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701903) (lf 1008926171754922074) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 8560009903114404757516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3178809) (lf 6936804515414115024916) (lf 1220741)) (node (lf 1368103) (lf 927836086473162780) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 15301640246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1022405086275698708) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3506533) (lf 8191147090228696973344) (lf 1171471)) (node (lf 8707709974640019669132) (lf 117656200593436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 13690896460) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1022420480512458788) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 136348502523932) (lf 8191345264005464424508) (lf 14429659287)) (node (lf 136901614280857) (lf 8265105209906579554348) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961242) (lf 14362001492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 1044959922616074328) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319063) (lf 119855827861588) (lf 1319063) (lf 1319063)) (node (lf 47834057990211) (lf 112162266251316) (lf 47834057990211) (lf 47834057990211)) (node (lf 1008928926708973774) (lf 126458870415456) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326217) (lf 7674728317161321299980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3260741) (lf 8191327227616722354196) (lf 335889)) (node (lf 7046766631) (lf 1026919677798285340) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1026932871938015290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915977) (lf 1022439171136667668) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 3359091) (lf 8117504229121800667168) (lf 3288604689)) (node (lf 3691421747) (lf 126452293746716) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1008918475173527628) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 1044959919260631078) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 138547525812270) (lf 12416393367) (lf 12416393367)) (node (lf 33538661785629) (lf 136350985551916) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 15435874388) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641107641) (lf 6124985642184786214924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9298122882434240004148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332555735073) (lf 138553901154406) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326229) (lf 6493974567954688507918) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3244369) (lf 6125039693076896153626) (lf 1646745)) (node (lf 15637881001) (lf 112155823800348) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 1026938369496236090) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909355) (lf 1022407285701640218) (lf 909355) (lf 909355))) (node (node (lf 3422724115) (lf 3506557) (lf 6789194543922755797030) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 810742499382820908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1135020364117213262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 1022438074040942648) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 126452763508790) (lf 14698111123) (lf 14698111123)) (node (lf 12685090977) (lf 113258154016814) (lf 12685090977) (lf 12685090977)) (node (lf 68725718491165) (lf 8486529212276024311894) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852565098911132447113276) (lf 6789095450437302304780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 12080627764) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714764496) (lf 1022413881831981068) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 7305586274501646270484) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 6789095454835348815892) (lf 155655)) (node (lf 12013887651) (lf 15301640197) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 475190) (lf 15638077641) (lf 15638077641)) (node (lf 1013430876934635680) (lf 1022424876948422668) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1812045835) (lf 3424597) (lf 7969714100451206758426) (lf 1812045835)) (node (lf 3959808043) (lf 1035940071326973980) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 14630469690) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958125) (lf 1022420479841370138) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3441023) (lf 8191345251910836518950) (lf 12013707411)) (node (lf 103915996995749) (lf 981879282806997036) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106603593) (lf 8486466157483194499150) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389599349) (lf 1022431477239513148) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 112155286781957) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 1008926169741606958) (lf 4765294659) (lf 4765294659)) (node (lf 123160135155916) (lf 126458199326806) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054572732) (lf 8191048000041778364428) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335435) (lf 3260721) (lf 8191075026037589147668) (lf 1335435)) (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893197963) (lf 1035945568885194806) (lf 13893197963) (lf 13893197963)) (node (lf 128108474179749) (lf 1022418280012775438) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 6493992592248802672672) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 126450682986524) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 927853679062138956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693613) (lf 1022424878290599968) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 117653515763717) (lf 8117540271112959230008) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 112161729380396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930329) (lf 126457662455886) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 972891875365814352) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 1117004865827602437) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 98964502659124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12913153249393756520526) (lf 9298194960918998990938) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326211) (lf 6936768482219049484300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3359035) (lf 7674692292762348781588) (lf 319495)) (node (lf 88859811120685952419553286) (lf 11543085084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 16643981366) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 1022418280415428628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13892722831) (lf 3457383) (lf 8560118000500578123808) (lf 13892722831)) (node (lf 1450033) (lf 1135026961187029020) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8486466156383682871372) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735087) (lf 1022438072698765348) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 94566925942828) (lf 8191345269503022563398) (lf 2214797335)) (node (lf 11585104750433446281242) (lf 119858310889516) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733439131) (lf 1026940568519524436) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440164409) (lf 5903597691702104670220) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403111055) (lf 1089620) (lf 10403111055) (lf 10403111055)) (node (lf 113812943986883) (lf 113261777895476) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332690051105) (lf 1117015861346893920) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162383) (lf 8560280119092047478796) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3260743) (lf 8117261029244364079126) (lf 1253511)) (node (lf 7046832169) (lf 126450682740764) (lf 7046832169) (lf 7046832169)) (node (lf 61029271347279) (lf 13825065018) (lf 61029271347279) (lf 61029271347279)) (node (lf 1117020816129425576) (lf 1022408384944848918) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026940559) (lf 3539315) (lf 8560280130087163756576) (lf 14026940559)) (node (lf 12148170915) (lf 136347898544156) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 9298194953222417596492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056437) (lf 1022431476434206768) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 981883680853491717) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 1026919677798285358) (lf 16980091061) (lf 16980091061)) (node (lf 51133398229021) (lf 1032276) (lf 51133398229021) (lf 51133398229021)) (node (lf 9187586568371679461560) (lf 7674512144379207122956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455658008) (lf 1008926172358901850) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7047028807) (lf 123157382692916) (lf 7047028807) (lf 7047028807)) (node (lf 6510223393) (lf 138555109113976) (lf 6510223393) (lf 6510223393)) (node (lf 3293463) (lf 7231862345302922264590) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8117261028144852451348) (lf 286739)) (node (lf 55528357404707) (lf 1117018059967332357) (lf 55528357404707) (lf 55528357404707)) (node (lf 5167996995) (lf 112155823800374) (lf 5167996995) (lf 5167996995)) (node (lf 811075) (lf 1022435872064864268) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3424599) (lf 6936714446720102334490) (lf 11476770955)) (node (lf 24741897609229) (lf 112158642372636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 15033172026) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3178881) (lf 8117414165925346115632) (lf 14161207443)) (node (lf 134702591025301) (lf 918828887084318764) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 963883578411368526) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 1044959920737026108) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237069845) (lf 475141) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584323) (lf 15033172014) (lf 14161584323) (lf 14161584323)) (node (lf 138553499295948) (lf 138552827412566) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523735135) (lf 6789122472035066576908) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597603) (lf 3473717) (lf 8191093040436098662420) (lf 1597603)) (node (lf 125906229469349) (lf 1106046) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 1008926169741606966) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074083391570215076) (lf 1022431474152505358) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112709673787531) (lf 3318163) (lf 6494001599448057430048) (lf 112709673787531)) (node (lf 103915460010125) (lf 8456405020) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 113263388508236) (lf 5839167571) (lf 5839167571)) (node (lf 16980484325) (lf 1022438072430329888) (lf 16980484325) (lf 16980484325))) (node (node (lf 98966248267908) (lf 123154362794012) (lf 8117450201319434911804) (lf 98966248267908)) (node (lf 94300641405253634983526424) (lf 8043708252224643252268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117012018962432152) (lf 13825458254) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147447) (lf 1022439175163199568) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 13825515598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 918844288368394372) (lf 1008905279020417076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025162959) (lf 14630764634) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 6936804511016068513804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506491) (lf 8560136008302017871892) (lf 1368199)) (node (lf 1035920284480454790) (lf 98959670804508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 136347898544182) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273498665) (lf 1022424877485293588) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1140973581) (lf 3359083) (lf 8117414157129253093408) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 123153758814236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 8412697194487219961932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 1022420480646676518) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 981879285692973100) (lf 8560289168072744091736) (lf 3825410069)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 1026943867054456916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 7231763265011608305676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966546575) (lf 1008923970718318597) (lf 14966546575) (lf 14966546575)) (node (lf 127007486173379) (lf 1008905279020630068) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510338129) (lf 9298194966416557129828) (lf 6510338129) (lf 6510338129)) (node (lf 3293455) (lf 8117234003248553295886) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253509) (lf 3244363) (lf 8117288050842128351254) (lf 1253509)) (node (lf 12416524455) (lf 112155286781980) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 125351037141050) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117020815994978472) (lf 1022425977131155478) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11879587985) (lf 3187075) (lf 8560081973902582349860) (lf 11879587985)) (node (lf 33538661834789) (lf 1135001672419229740) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110881943) (lf 9298276018015710412876) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 1044959919931719728) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 138546787041326) (lf 1548473) (lf 1548473)) (node (lf 53332555767837) (lf 8265123247394833252438) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040507) (lf 8559955859918876213260) (lf 1040507) (lf 1040507))) (node (node (lf 1319065) (lf 14630469639) (lf 1319065) (lf 1319065)) (node (lf 5973352521) (lf 9298185932829023305780) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179345) (lf 1022395190134030348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 8117414147233648443406) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 6493974571253223391252) (lf 1138821)) (node (lf 55528894308389) (lf 1135033558995271782) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521091) (lf 1117004865827602486) (lf 6107521091) (lf 6107521091)) (node (lf 1859779) (lf 1044959917515800588) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 3227993) (lf 8191183115727181119514) (lf 13624369291)) (node (lf 33538124849165) (lf 1026933971449659420) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858316945) (lf 125352782102586) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859787) (lf 1044959918455324698) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 98959536390149) (lf 8117504237917893689392) (lf 1220629)) (node (lf 9002857885867424759972) (lf 11543199788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 9150566958536455831630) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 1022438074846249028) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 136347495383045) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 16912449582) (lf 1613893) (lf 1613893)) (node (lf 69825498701915) (lf 8412724223781565628506) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523817057) (lf 7969714092754625363980) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 303109) (lf 3424567) (lf 8117360107336654782484) (lf 303109)) (node (lf 8412526037914533249156) (lf 94561624227868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132458639373) (lf 15033172022) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3391845) (lf 7305703374689027883040) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 1035945568885194780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1008918473160163404) (lf 6107619411) (lf 6107619411)) (node (lf 16980484269) (lf 1022408385884373028) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546404981246148614) (lf 1089564) (lf 8191291220809935880252) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 11543412780) (lf 12416622745) (lf 12416622745)) (node (lf 52233044189211) (lf 1008923970718318676) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798679) (lf 999917871176597592) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319067) (lf 113258758389838) (lf 1319067) (lf 1319067)) (node (lf 1026932878649892996) (lf 8043699249423435006004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070935) (lf 8486529217773582450784) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 8117414146134136815628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3359043) (lf 8117504222524730900500) (lf 204805)) (node (lf 2751782949) (lf 98961684070428) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 963882476215304250) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196222757233557544) (lf 1022435872601735188) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2214731789) (lf 3539307) (lf 7674728328156437577760) (lf 2214731789)) (node (lf 11879686289) (lf 125352782102556) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 8412724216084984234060) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1022435873809694758) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1116987273641295877) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 126455380754476) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817045) (lf 15301640276) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775325369) (lf 5682263784414951669772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1826967) (lf 1035945571099918422) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 1135006070466052148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510321753) (lf 15301853284) (lf 6510321753) (lf 6510321753)) (node (lf 3227925) (lf 5903651735997144842254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3490125) (lf 7305793441184017317910) (lf 1384593)) (node (lf 15637749925) (lf 123151745237020) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 8456405050) (lf 122609573945487) (lf 122609573945487)) (node (lf 893003) (lf 1022439171270885398) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3416479) (lf 8117414159328276348964) (lf 1204243)) (node (lf 33538930286613) (lf 8264952087519248678956) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 981897974504915022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 1022425979412856888) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 1135006071204577332) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 981897974504865838) (lf 1515681) (lf 1515681)) (node (lf 68725718556749) (lf 9298140915524447191126) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056411) (lf 5903651734897633214476) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 1026943869403299936) (lf 1843361) (lf 1843361)) (node (lf 13490512069) (lf 1035926878798266420) (lf 13490512069) (lf 13490512069)) (node (lf 123709890961569) (lf 1022405085738827788) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 7305631310497920057364) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 126452897923174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 1135020364117164086) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280644) (lf 1022405085873045518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42333143932939) (lf 3391835) (lf 8560136011600552755226) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 117653516222492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556881) (lf 1032250) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224444023323630321834) (lf 1022418281220735008) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83417800140907063963435012) (lf 112155286536197) (lf 8560136028093227171896) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 918828887621337132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 9298167932724164952142) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114357) (lf 1022435875957178438) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 1008918473160097797) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 98959939256372) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938767) (lf 8486529214475047567450) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 6936714439023520940044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3211577) (lf 7969822183543728963604) (lf 1351813)) (node (lf 56628540203047) (lf 94563637493788) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 1117018059967332406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143297191) (lf 1022407285298987028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863553039) (lf 3539301) (lf 6936804522011184791584) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 1008926169741606940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1117004865827668044) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 1022424878559035428) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 138547525812252) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 16711622825) (lf 117659287601196) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 1117010363385823316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 1022439175968505948) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966595735) (lf 123154228576340) (lf 14966595735) (lf 14966595735)) (node (lf 56630687948871) (lf 918833288486420532) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843297) (lf 1035951068054077536) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8117450174931155845132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3293509) (lf 8191345242015231868948) (lf 598033)) (node (lf 3288670245) (lf 1035926877187244060) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 13690830906) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915945) (lf 1044959918052671508) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436088337) (lf 3391859) (lf 8191291205416773091360) (lf 5436088337)) (node (lf 3959857203) (lf 16643981340) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 125358016593996) (lf 52232641470487) (lf 52232641470487)) (node (lf 811059) (lf 1022418282294476848) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 98964972421172) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 138550008840236) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 1135033558256894036) (lf 51133398294605) (lf 51133398294605)) (node (lf 136904835801273) (lf 6493920523659648335884) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528777241) (lf 1117010363385823237) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 8412697181293080428596) (lf 1646665) (lf 1646665)) (node (lf 6510321697) (lf 15436071014) (lf 6510321697) (lf 6510321697)) (node (lf 3162391) (lf 7674566188674247294990) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3260753) (lf 6493974574551758274586) (lf 1646761)) (node (lf 8560118009301034123428) (lf 963882476215304220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297806) (lf 14362001466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811083) (lf 1022408385213284378) (lf 811083) (lf 811083))) (node (node (lf 5570207763) (lf 3539325) (lf 8560081975002093977638) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 94561892745260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 113258154065998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 1022439173552586808) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 126452897726518) (lf 14698111115) (lf 14698111115)) (node (lf 12685025441) (lf 688174) (lf 12685025441) (lf 12685025441)) (node (lf 123709890977997) (lf 125358687682646) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664395965) (lf 6936669403027247153164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3422855203) (lf 15033491552) (lf 3422855203) (lf 3422855203)) (node (lf 14027399365) (lf 1116991672091082804) (lf 14027399365) (lf 14027399365)) (node (lf 8302034753247350751392) (lf 1022418279878557708) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178789) (lf 8117243013746342936596) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1a932c3390629211e30686c30e7208fc31b47b18f62211a931c6eb09d61d92930c60b116a20ac31082fd0c920ca43b14837909623b441b83249033236c40c5155882a455292fc18b1cf549761df8f22a4b741fc80b818b1f19457e143915ea0fb41f47c5818b2029496625b85a10a7921e646d8878a4af49547c8818b210549560c181971efd48ce2639232a4a700f401f9246a4a30bac381524f8ee60a1c1a2524d85fa22ee45d88db105d492e410884ca3234644371524984ae3b72915d22b00c502b6031922b0159491e19c831aa48b236c45d52438d7e18d23dbc8e90f6e018a920c48f2407480c031523f917223b447c523d82ba020291dc1550bca0fac90cc1eb2432145a91cc8930fbf23bc3ef52378a4e020246fc8f711be1b8a91ac1e5242f485c3f152338a32048444ac8950fab23c43ea52318ff607aa917c355162948b657e8355163514661f58518a457484c3da52298ff607b2913c55b244d1f3e41488af0f9d33366a285771999489e2b28561196d489607c8134a397472c9128cdb0abe354a912c5570ab233028e5cd9b19a615ac6a547bfa3961efa911c7310e723142910c2df05c62e9290fc8ed106d487638b88e191da2384371489791d2225a90dc7f70f8f23bc3e35219912e485e47487faa3fb485c8fe8d76a42f16842d28d18a42b231c426521391e21efa908c16901de0202907c4050ec148360788080a41707741c14d718b2e35c2904c5a10b463412903c883099d48168b18834a4071edc474887c900723a4401520181ce02028ffc16b0101229639985a1096e14f445288b3109e242c1a4867d0f2147f62d18d0ca3f70a141ac8348a3f3214442a88a6911f23b444751a18ee605dc2b391a0a3ef215442851f59072231e46d88c6a3b31dcc8ec51f3a31623ca8f8c4b70b2614ea8eec60d23b9474634b86fd0aa146262b986ad014a462247ac41b08a91fae47787ea91a71ff43dcc7b900c521064748840908b22bc42247b18f62205244ec8d30d091ea62c087870dd6152a296c7a911e914a6481889c89ff018c8e8833289f314a403e852c884f13fc37984f88847109c21180308c73183431c51ef8c2a1b2c1e987410c8d47b6138826b0c55093630a86190499233e3d888cf0d0947ae2d88604a3d31df434288f31206233a3d6c7ad1149227e47b889ea3cf10ac2148030894f129c44f51e5918a241a8f1c6170c3200c28f0c4b90b6e154a43ac8db10e945d62c29174a3bf12c42af853a9047184c39086af0c551ebe3d78822903f207c462c8ed118947761df8638a3a71e448e982c2a3b71a1445188db11a546168c28790a3b30b8c1a251d7850e0b8c1a651d5895e138a410c8db1041474e41088db1211474642187b991b21ee28e7c38b07ad0c7e01f826b040208da18ac3150dda0c7a8e6c04f04da092a05ac03b055a02d28e5c8f10ff1472625c854c820f04240838702a38f00f438f812ea38b0fe423984a4a3871bd438084f6a1b30f941f790d8a38300f40b18080a37f080411a51bd84ee19aa8ddc0510722106c1ea50d784da09ac15b50d5a1aa0f8c1f090d6a1ab43641f490d4a3730fdc1fc8454a36f1b2c8dac41b0d3d429612c825f214946ce027826f0101049e0828126a36304140b18126a35f01441fe8080a35b0abc8d451aba35202dc35c82b6a35300ec05a480191e220028d3c26b009e08041274005809e09b41284001801a0014000806307821ecc431c8ef10c5469624e8080a3471db4423884f0f621eb447988a50a7a14fc36986770ef946063b9841102ee46043d88847113a46861a586e10a8146063f88871230206b28cfc21906ba1eaa8cec7750d5e1c843c2519b867e0d040405199880e02028cbc7110ede1ccc25791958ce61df447987b1108e23741a286810dc519ce339867923271b8c1a2919191c223b4425518f820604b28b4c7770b5645a23d5c57907421c54052860b0c4622e43d5917f902e21cc8b08683087d21266ef8ad922fe21246d2518780ea14aa8b6c8770d0a1eb446a48498f2a37743cb8ddb0e361ddc3b78a15142632646208b9305c645b439a86c7050e0d1442388490f621ea43f889050f2216442ce85d30b36461c2e28d271b0e05bc0e4817d02fe12e439f81ab0a0235741e6811d00622fcc30c82e70e0546360be817f0061456625c877722b2154c21483d6a317240c42344a78f522412250c4a100f2129a8c4c489081a10f28a8d1510aa5461e3bb859d0b36349c8ac8d86a2ff45fc6ef51618d5a45828c2d1650691457630587170d4e45728bfcad90aba165c2df87950f2e37746ed917f193146062f3843ca2ff1c6c3ba853515b21dbc0bb917f114a1eb4427916d23020b7c5f983670f0a1e1c8c1c6b50b0d45b61a7916ca3031dbc1a3517f8a7a12c46ae517d913a12c41d087b11106132a8bdc6130c5145e63f188e90f9545de3bb841f0aa145d635a8788a2e70d7410c811d205545c619c8318a2df10043b0516d8e361dd41ab8b570d6e1e128b5c777097216d48b4c4250a95459e3bb84b90b6a10942a95165920a458e47b8848a2c3029414f515f85be0d128aec2190c45456e3e388ef10f5456621284b90aa5455e171834aa2ab1dc425885610a75454e1c583f70e3a0eca480c9031201454625f84c10061199e1c883dc88db166420683bf08d91996332807f0ccd) (ReplayFast.packedGroup 6 0x14f28f6c6410c8a1a1c8f692b8a57b080c11952bb823a0d84269877d111623f295cc24b040218aa95bc38b07a94ad635285050e2a12bc2b583a1099610e443a8888a5671c2425b850923e14a0e2c29282a563149432e8760a55f09c412552ad86c21df2955c3a310c2018a954c50909c54a9e35787210f054a961fd83fd0ec118a63308628a5471ac41d6917aa543237c482529f8f5a21ba8f8c3a123e14a7638d9259253710243b251e9881a47a294cc49b0c094a5e60a8c3d161230848cf8a68a52b07e48cd529384fa19a2948c1630255465610c890285a31ed441482d0a29f1a948ca512d8e9a1d248965129a29e44a28f8c55f23e222e2947c495251b1614301528b920a227c45c52898d561df2943c137250b1f7c3d352838d6a1e0a940c68b0f0549fe24a841b08f123062ac84111181498e2ac9262a4fb132c44588bca4f71ad42c1878288db12242365277850e49da93cc4250b02152a93bc35b0efa47cc1a452718d6a1e128a7c74b229d49ae35a8788a4c7104429d52618afe152a8f4c76d050e0d6c8f452598e361d8a92ac27b0cd1490e2589225882a14ea8fdc2d705aa02028f8c4cb23bf221c45051d38f6a20a416951ab8b52468625c854aa32b0e8430f51818d461df28afc2870699456613d866c88f71a4c23d515787160f628a8c79d0f4d22e620888b892071c5c93048f78ace4602478c04924e102b601980ac91df1dbc8e948ed8eda4652474c411234122963b988a491cf1ddc8a84675807646aa339c6750ce518a630986288f531ddc3d448e580a245623d5c6ad0f5511b6360846c91c71bcc93148dd833649aa46dc19924a923663b9915e91af011491248d58c1a490a468c76f24b123363b991fa91831dc48f848b98ee2477a1a4c7730691187e305861e823f00d408f46358c1a18d210ec0370439087e01b821e843700dc10d43a580720e921d1c03907450e9e01c83a6815700cc05540a78066029a054c033015104de0228136826b011409a4139808a04e2099c0450265048e01a81228183010c06040c38086030a062c0430189090e0238242848b011c1224241808e0902092c03502490ea601c83a8844300dc1104247808e091a090c035024122de3b99156878701241e143c580920f121e0c049078118de3068636910b23dc44248b391ee22da42bc90310ad0e26481838890ff240c46047a391b21e8a42ec8d910b9204646c8810900b236440247c391b21f0a413c8d9104d1f3646c87cc90cf236443f485591b2219a3d0c8e90f41203e474880e8fc723a43f147d791d21f5a41dc855107520ce42a8832903b215440e489191662242445c8b3111521de45988768feb22cc3fa489d91b62272416c8ed1059221e4768886916323b445c485390a622c2430c85310c1226e429889a9103214c440486b90a621aa457c8af119920a64578828902722bc4094807915e201a3cfc8f10f3d216e478885a8f3b23bc3ce48a991de22a2405c8ef10151b8e47386e290df2394371486d91c61b8a42bc8dd0dc51a1646b86848f7b235434247bb91a21a1220cc86f08310fd643683f48713215c1c440638f7a018a3dac7bb00c51ece3da80628f4f1ecc03140158f4e00523d1c7a300291e963d280148f431e8400a479f8f3e005293ac3a10d4a1c5421f809b057a082c31151858d8e1dbc0bb8287230921464288855121a1e421a2c77306890d363b9834c868f1dcc1a3434b8ee60d2a3bec76d0ef91e463b787908a7f1dc429f45438ee2150a29dc7710a7514f63b8853c8a831dc42a046218c161882311c60b0c45467e356919ea4df0144937446f80a211ba929c71f24a502d607580b4a3db184c8f651cf80a2473a8bac77522e947863bb91e0a3931ddc8e451bf84d646fa8d8c03d2361049e01e81268497013c125424f809e093a129c04f04a50f6602883d887bb01441ee43d780a20f5a1eac05107a90f6e02883da8ccf01443334251809e094211ac03f0469153e3bb854e8a9b1ddc2a645538eee154a2a5c7770a9515463bb85508f0f1dd43c340b9807602e205bc03b016d082630c8208872b185c1ca412d807a04b2094c03d0251032e02580ca8c8f1854323518f807a463a0a0c04d028102ee01d80ba825700f4095412f807a04ba315c6130c5518b6309862c8c8b185432246438c2a190a320c6150c8108ce01f8232847700fc11d4237807e08da11cc03f04710ec602083b0875f01041d743b580820ed21d9c04107650ede02083b68c5f184c317478b8eea1e2a3c4c7750f111e163ba87848f071dd43c14021807e00828e8c77723a10936027824ca2a701048a952738a5e18123cec79d002949c607083e324810e4e1ec861707261c0a831cf711fee062c83144bd8e06045493844bb897612f40185133a266432c2f090cca267179c2f29132a4e31a64938523382a200e491952718d2e02648f1446f88de49be1c883d6a4db1ba4378876085371a9c10c829aa4cf014421352378c1618346e74cd38e621ccc6c546298e3a45bc314476b99a61daa68fc73f09f61bac3b24cd38b3a165c68c476b9a3e168c6cd47698ed21b943b54cc18a4a48da546d267151a33042b18cd2a4d7060c0cb8f84a4d3149c3024fc59f8a066c0cf8f6c9f8b417c0cb8fc4804301a401082369faf3f5c7a3818b1f91499e93385790ace352a933caad0abe)) (q (ReplayFast.packedGroup 6 0x3a9aa27cea7098e3ab2a26c593096e14f2a25c5e71e2551262f38f30a88f179c76154458c26185c1d954439d56178475647b5915e1ed2a20c6150c2e13b41ec42cf85820b3aa1fc5e50bce3ca2a1ec44707fe0ec2a1dc3211cc5508e01e9422a8733b2472f82f91e0150de0b1812ea86b184c30a806b00d219a2a19d4331c22065c72c54338336067c6f854319d76187477a54259e820624a1252318f6e48c2907c6f10dd2101c90752a58de21ba4952542f82fe05f48f1542d84ea08daa15c7170c3a0bf2a14ce9f1d320be471e54279e463ce426e8e76881f1a941cd840f087d23c623288f0a84b3a5c7a0819b033e397c70b9423820a508604691e2a83f184c30a941d80fa01ec334541b8dd21e0aa0cc8a723ee0d1aa0bc407282b03cc25452ff8e4a4bfaa09c20505d5501618f940528231acc8bd540f82be13cc0a0540d82be13cc1fd852ea8170e2c1d95409884a11faa03c26f049d50161008232a80703ac8d4540182c204aa957c647255e19029ffc62f04ee45ea9fed08f1f3e062c81553fb8d620eac31751119f7243e41499110a7f303ac0798458a5c303c497053f7883e15fc2a753f5883e152a9f9c4b909ed4fc61e9874109ed48a63db9228a36f18548db53ef82de4fb620f91e0a7d70d9418b53e98b5247229f3c5a924c14f960f8851f0c094f8e3a484caa7c3227443653df83ea4a629eec1f70c094f6e92288a2a7b3187c21c93d790ee22f28b7c3b7080645ba9eac27704754f4e16e8856a7a30d9c3c353cf8652140c3b253cd850a0d129e5c6b526514f26100824a91eb125447a53c78dea0c5a9e2c2310d660ada9e1c1650a554bfe35992fea78321246de483b908e08fc465883b064d1a4e25084ab01ce120a09dc7590ea61c0a087c02b004a04ec9b7410d8282043c086870288bf1a1c349845888af117c3458456a77f114c222869e8fbb0f841c381210fba0e8a9dec161025146d61d983af0d6246d29ddc7df02654ee607d818302414e662049398a76f1c94317482990d61fa2240c11705f2131c18d8bd088f711ec24042cf8f6a20a416753b5874621843e253b381da12a29d8c133001e09025a0cb410a1e14345994b41967214145a047dd90c21f729d7c1690a614eb603f807709514eae1f387b6a7531a2c34e82b6a74f1adc9d2c7230f154e8e23a80ca80470edc1d7852b0a5e008c3318cc0a743231c436411182221c0a9cfc0f902414e761018236862709dc0158107062618963128236a737047c00480a6a7331d7c33653978c7a19a29cac10502514e4e3e688aca723023405b538f864207f4122538d80ea12929b0c11f26c204d29c5c10102f604d43f187eca713023c07680b6a70f10942dc8552a70b09cc11b538384ea08d2313c627076d4e0625c84fa97ab1c5438b870917a94dfe25b84af1a954df68c888d8a6f7034c06890b8a6f30224061537781be03547ee502d806a00e401b902ca6eb0fbc79853739e3e3b5c3198f3c8caf1ed44578656a6e312dc2578d4c97ff4dc45ff87191ad54dc6385870d17b1214e42987e8a6df12ec27d52bb8e264aea8abc3f722ad4db60fe821a9b0b0aa411a4d719b0a35c46bc536b82ca04ba950c60b25410b8605281b0841b0b841068302a6d31e5457053678a0a047425784cea6cb03a405d5363872e140c26a53618faa1f829afc0e301754d763638790a6b720b417f5359823a0bfa9abc2630f714d561b192898e224a2298fc6a5263d4d4e208843e8fe314a43f8535197ce36e410c8b4ea69f14342828d62a69b1c6c3b0534b8bc210e29a4c20b072e18ba9a3cbd306a62aa29a2c07502514d0e35b934186d21e1299ac719266923be36388eea67f029421f5335a66a2f4a99ec6cb0e820f4c320533b881219ba99cc11d15c54cde10c87170c414cd638a8beca6671a0c1a653318f2a3542980c35b15bd4bd697a8deb2602370a997c6db0f214cb63ca8c8ea6570d5446c472b8e562382994c72306ce1e12993c35b06aa2982992c6790ef94c8e35186ab16a94c86258853ca63f0e84311531d8a5a1df298dc2bd08a218ba971c35b02ee4b8a98cc79517cd4c5e3c992f2a62b147498353138e821c0a988c49508364b1e36592c6a61f1c948bd51ed8e3a47b297dc67f0a75223638986ab25f52216442888ca61b022c0184ddb8e721cbc6ed4b938d8e2e4a985c17711494c2639e9302a60f1cfc98152ad8e264ab2982c7410c8d139628484e4a5d70b8c97553038e3e0ce43b253018f2e379a97fc2310c554bf63a08642a3eb1ce411f884723ea0c8a97dc35f0ef94be6306873911c14bde3ca87991bd14bd697a87990f26371297acde925e71e546e047078e0e1c446b152f190ae23ca469c8d303c54bbe3db87caa5db01fc03d8532a4170b1c194920aa5d70b745d852e98d024a7a8b8c71f22e14b9e25b84b11a794b961718346a5c7468c1a352e181d2116296fd2df17f60d4c64e52df86c20d6c5d852dba5b62b2a96ed2dd06c20d745af52dd97f60d8c57c52db95c21e6456f52d980ea12aa158c2b10d3d4aa625792a8a5af08c496ac6b30c5d4b4e1428348a5a312bc2655203a4061232967c08f23514b360b38080a4c3107c93052cb892a15fc30151ed8e7a47b2964c7f503594b1e1e98478a58b0e3c1d752c38e322382960d2450c3d4afe01382eaa3db19648f652b98f5a) (ReplayFast.packedGroup 6 0x54f61d7953d0765561607680baab071014297430f861e5412ac0c4dd020204da322c7410c894c3e119930f046955fe12e861d03fa0872abec71d0c5555ee345847eaaf3147421346278806189aabbc5c908d2122a115c129025e0094a84822b235155d6075954e824b0be4092557381da11349c855718d0e1a5415b556f904e1ff2ab6d54d157e2a842b68ac6aad71cfc280519984f6466204ac097012a1a7aab4c0f304f60b62ab3c0f1095555961738030a41b51c417f415b82b64832902c2e3064e48141a252d18aee4b42ab1c40d0871558638d9282a5e34ab416e92f0aabf1bac379876491c7109c39f88e309ed557630b86150dfa1bc427b955b87f20f5a227c777089e02348e8808e88af115c22a5559844e0822aabc6170c2601f41d9410982c204a49ca81090aa1554e1a98346aa9f02348d44a7d83ee29f4aa6d54d0aae15742ad8aac94fb29f4aa74d9b957e35142bd8d9aaa9f553caab857b2aa5555e0fb8d50aaab02c41458098aaa707dc5654a83aaa62a8c2bb8a82aaa715f42bd8cb6aa9f07dc6e14a7daa9e29f222bc6b92352115aaa7c56f0aea359253ed54f14f955462a881b90a95553e2b68ae0a34316dc8d04a7d8aaa2a84556857114fa107c0db81c50a9d5536aa58acd0ac22a8aaa5c5690ac6354a9cfc145273d55263dc88990a2d46ee23d91572a4246ec365847eaa8f0ebca90838d08f146d695b838b236955163258332aa8714dc5585541838a0e0a089c3d50c860f62088c113022154fe04280cf015154f6358862a8027004c10e551b88c6546a00cc01f003205942028080aa770fec0405539811253b2a7fc14729fd1efe3df80a8a96303b4a58553785f20ccaa73c40929cd0afe076844d271219d215ac2b50d1a0afaa9ac8290789539e0b494e6aa67065ca98c1ed27361fe2a97c025235154b60b5875f0685485e90b81eaaa57100c1d9552987fa0f62a93c233282208daa92c451016d548e0b5875f081214baa90c38b07ee0ebaa8fc0db086602a2a8ec0870151546e1f183c0a46b051c91a8134aa3309f4040551782660cc4a8ac8450fcd544e06780c2aa23022c07180b6aa1f0e1c27083c0aa1b09dc8d7550b820a536a9d5c0492755542600c801f0101541e10182ea802f005c00e8080aa0b041c094550387c6118c245539ba4264e6aa80c07500f214caa7fc04511a553f646f88c30c71471e09591c7020d53ee22883aea9f309f433554f789363302321c6cb0c8553d61859290a77305349dc54f3861646c2047c08f01221a7aa78c40502be13bc29554ef88d2030aa76c46501850f0e1c38633078553a607191a8a9cf00ec0748080a74f0f841c383c10746216c432522786d64e9a8e5c38f0769333691391cb199a15b42b88cb4a44f489c8e54a8d951a539ca7494eb8af615dc54054e9a9ce2a842be8cb4a9cf15a42b0856514f953962dc854aa9c7137409a54e181f60be408f463d87fa18f49375357806e052c02283f326ad537e07d818f02a2131444ac121112a1452a6ec0290195536e0b28128a30f01e48c354d984ae07f410f523181ba48c28ccc0f32331535e04480c0861f0c3ca1b48db91b63d5c0c38f62a6831adc3749340a987530c0ce81871be90af615b82bd01d602daa6ac4dd1cf1435e86b824e8b9b3cf42e68f42a9a7024c8f154d19d1e178c7465421a9425082a67c5e31df53bcea5a8ebb1de60bec72354cd81a238baa65c4c71551532671e81511d59339630a8ce51ac60e846744ce58c9633941d08d5ca95f184c5f654aba9563c6c1f48f30a49352bc9248ec8a98f0bec9b654c582aa053472b54c39d0e061470154c1807e00ec15e54bf81ae52f604380a6a70b184c30c9384a977059429954b981c2034c71754b782b2040c09454b5a96a392c17a8e3ea96b0bdc17c8ebca96701ec115812ea963113405b54af84c6097475b54ad807200dc75f54ab87e20fb478954a9a95206640c38e3aa953392c0c18e86a94f035c06f8e0aa7371f549cd4a87950e192c54254a588a20ed2a51cd3b1a7d525e01a80391c9d519ea338e03032e392aa33c199292d077e0ef9466a943007403280b6a93f517474b4d278d1e1a5c23c8d271cb90c36186942ca93b3cc42f18f3ca937011c0218e22a933022c0655497833a37c2a4ad4951dde096476e549584ce0974765544187f65102a49d4911d5a3acc2e48eaaa923524479485cd1e5d52462f185d11e71523e72b85e31ca552363f281349a4f185472f8e531c82394423186331a4d522e0c18e94a9133a9c0c18e88a90f3aac0c18e8c995f348465783a119f5521672884dd1c71520e0c180fb2465520644e884d069551fe1608e36a8fb17e43c1547b8a6e39d2a3cc161025d51de3fa884e997732fc65d864b197151d609a92390a2951ce082812ca8bb517456f4127824e019ca1147bf8f7e0792a16c6130c3250b26decdbd0c9636e2a38d18b105551be77c8ef5086637faa36c47507ad51ae30e8ea6a8d3051c09a546781ba474aa32c049008a39baa31c5e51d6934ee30986151a76192c69c54618de21bf430a861709fa13ec23883d6a8bf517c3a4874b1df5517e780874d1e795176309861515b2192c568545b818e11faa2cd4590bc6177479a54599e5617647945443a87e510aa2bc34b28ab1a0c2a054538c26186413b8236a3bf477c2675451a896))) (q (q (ReplayFast.packedGroup 6 0x864a7e53e387424f8c8a756838ede183435f93e0a3270b7c14287290ede182c8c95681a31622d2addc8872c754a26364840d119d23361ac88cd25111e863be86772b751d1e258811d0e160b7c0bb83530e8e1504341867f23220d2a20cc7a1083159fe1d58394acfb1afc31c567b850e0d2a3a3c2df0e16228445387ad110e20b48fb84cf05fe0d2c3a3868110dd5306a60813f03b50dae39186b706d61e12a60c69d085210aca60803090a7214c2d35679884a16e42a756778b6e4722466d1f3119956deb2e95b6aceb15e45665673ab821402b38c3d30e821b2c957566f8772120a959c5a125651d16305884d1096491447087450c3d59b63d688b8a4d7160c935566b847e18e2921c5a3248559963b991632cc958ee0c4963a914b05dc2b188a484d709ac12744a7894e4892b34c6eb0a01599e391927aaccb593c46f560b812a582ab31c1a31eed5986ae092aeacb72d543258b56a7a71cbc9e944018aae596a1dbc401076d59668b695628f7710442af84b10c161a941d096590f75597e357862eabef12c4afb565d808200fc31755b7ab6e579ab2dc595248544b6258912cabe312bcaf844e5895e1392b2cc88709951cae2bb857b151d144e306872a8a2314442899228acaf1a5c381563f85c61c44b1f56078afe581a8f3c2e723cd5956ab28702aca71c443b69651895e57d2b27c6810dbe0d12b1fc4af2c7d4e0628e873f27010e9630e83a4ac9b149c28e8140ab771584add564b8ac215ec564564983163e62b23c3a12ac559161f59548ac871cf4320562b8a0658aab20c40d113947a635486c923d158fe39d88ecac7b05dcaf55617a31614a425881772c2d58ee0c184ceac73013c0288646ac6f1a7415c5635848220443f255eb896257aa90dd21b03c91efe04380d7030a1efab19c0350072134aafac60d2be9041e083812cac6310942d5854ea4a300b40179250ac5f222c418562d8b5a153ab15c117099d58a63d187e4a7af4f5cb0d562789965896445886eac4705dcb099621a3f20d22b0fc4b90e0558762d493f2ac37157c9a9561982de0d2ab0bc5410d060d22b0ac08d0301584e0bb95ccac2343240cb9044a8af14a48c59456ac1f0094094560d81be043ab05c111030158262d695a4ac0f16b49fb95a523191fc6ae687f1035d563eac795ccac0b0e5c269560383064252b00d5ef2bff212cafec5410cfe2382722ce4510ad57ee11895e900520af2afcc4b102ee57deaf795ccabeb1cdc47055f3895e363a40fc2c3103e18da3d2c8070f49568e17395a2abe3142426755ef8ee6228445388e123ee1a041a655ed88020ebaae6c55f2b9957ae20a8540ab470a24ad155d588365752af3d3b72bce18aa272c72d09c957a696b92ff2bcf100c1d755e5892a106c22d55c98abe5722af1c0a50d5a0a72af0c40d087d577e8258fb7032e433aaeec6ad1139576e0d181a5219d57660b1939497eb08fc5fa55d7882a150aaeac49508fd574e6f395d19baa192c6ee55c98e2a0e84ae495cd89625732ae7c199033a3dbaae6c4110a81572e0cc819d1ec157269ed8622ab8b03ac05d438d871a0ed2ae1c6b511e941feae195c5033641faadbc22900614ffe9ff95b7075d571e38e865923da18ac31683f707161ac41d7507fab8a063c83f55c5a00a062480b55c3a17640dc0c19092ab8301441e88030ab7f03b4aa755bd825a410266ac5790ac63352addc4b10a814ce699c8bfc8bff11ec20081b50bfd56e66d98d330b3e364aadbd3ff00fe100c119862aab6b082c31653ff8c5e4ffc11955b38e521ccc69f4e019c0256bc742468588221a1444e91f7114623a2ad8c7ad0a7d56be04680b890730a1c171823f06460b0c4108838a78f1b949e355ad8f26358aad5c0c708f51886351870f0c41479e38082e923ce154aad4c13103b5569e2a6854f098210ac01855a5897e10a42a555a3844a08228d2c49f234952063b99480ab4331c455481771a91567e35b8b36a7cf12e49f3559d8d4a32f23d4c7890d161ea2acdc76f0d8e0a1c44e884d11460d3437085409f3f02941ae8f9eaaef2f342088bb4a79b0b7c1a893cca9fb1c5c426884b248a20b4310874b05f94e6630694fc80471004011531b8d624c6a8dac3f723690e4e0288392a5a30fbcabb52358e224b42087c101246901be037810ea5c709f49cc483b8e7220ea8f8c56925c544b638a91f0a25344b4894558185c64f32aaac14b2b0104960a7812482b701340ad54e1829e5382227c44d089d54e606a9538a9db0354a7654ef81aa53ba1e1c3ed0785538e0a594e2a98f095ca635421807650829f2c5b127c94f7e2d993dea5631cf495852cb8b564b2a1c4c60f071113d60af84f4a2b3101c8ac462584ee1892210c4212aa953c62f794f0aa5b09f4a9654fb880253eaa72c42529c94db612b936ca97f0614a5f53558af64d526c2c2731b094dee06a937aa6ef03849bb52798b5649e246bc14511ad235639888d4ab3309b412751d78ee6475aa74c08b29d14f2613593c8a93305849ca540b87ee502a071c0e32931565e2009444a5af1c9496b52b787ee4ada237c3f908dd473e1fb91cea37f00fc8df556585d25592acac197207922560a88894ab2705dc29f55918b4614faac7d1f9069556362538790ab17102429951ff84f247faac4c4072b0f09ec33744f589ea0502187c163061d) (ReplayFast.packedGroup 6 0x21d490f91ab0d3a4fa49f385a90e5e07dc30086030a361214252807700da019411d918d041208f4191832b14c22be45de8bc717da1ab42bc964697bb1d0c5a1454f8a9a153c3759280968716042d681f7090f180430182ab080a01d425296c124f50b2e385834f0e5e0b8c16584871c02241c482882d2cca2d0c257836517b938066c78d2d0c231b142d28790890f0d3c0fb92cb0c220d94243461185961c2c1a7872f05c61dcc1b682ed15c228845128d8f19d62d7c25785090af2589c14293a92b020294356884d109621d440c888711c24584af884cb0cfe184412f821f02360e7421e880101c21eca5eecbdd17ea2aea5a1c2e322c65994ac084af16852fd638582e32d1520ce1428e012d4d1b8e36396ca859707dc1a782cb090f1c2c1718ae117f60cac9f1882b23160f2e46c8b9685974f9c1b28ae116be4ea49f38ceb06ca2d7c142834f2d4e213440c916104be212c90f8887118e21d435680a50af2289451082ed0b521c2c1718b970d8e0b2cb518ddd079634b42068299087a182c36e8611090a121c10f86051002140c3d9811b099d0f2e3a084b922ce0f4c0e4850083f31e4c0fc83cb10660dd4171876f0e5e1c2c5708bfb06560d4c9f18ef10dc520ceaf781f705c61dbc397870b07060ca4a1b8ae117f60d4c08e93e31c921b8e41995f30dc5196e155816b0c010f2e0fc96c72bde0f2c1ba872f0e162b845fd832b207a196c09743cb83f22fd41e54ea1a592213a5fad47906ee2b8481e8bfa879707e41e583828cb716a425c82e300fa147c09e842709f61d04472816f0cb6212c8eb834706a62daa32dc2e3105a487c19193e317ea2daa1e5c32905c61c2c5708bfb172e4b7c90642bf80ee01d41a141f9ad8e57bc3a181f9057e16b40fb883907960b8c3b7872f0e16363c257850915c22e5c67593e10af2589c3068dd51bba3a845138a2316be4bfc32d91fa9d4301ec03a833705b21accaf492d7046257ec0179521278e1a5495743cb8e8607dc2d68839079538063d895e2907315fc93082ab0c021bac38096be857f57bc171876f0e5e1d0cb6483370b5a07dc155857f107215543858d8f16be33ac25785092c4e375497f93c50462548c14582b5057e181241cd5ef0e860aac2bf83cb851a1dbc3858d8f15c22e5c67584af0a125a9c1ab93e1014a212c75095bb1c010aae30095830c0507e6b63872f2bde07e4a6082c70b5212e45138a23172e2d7c36382ab06520cdc41c91fb1bba146c3a083cb09ed0aae16b81f70b5212e415591fb0a3618141fc8427238613dca5b96c285574f9c2d484b90eee01f428f813d27ca518427d8427238a12949e3842505430a84155869ea9830b1c9f393a9850a33ac57086ad014a5a9c1ab87b1053907e6af796c9066e0cd40fc96c906524f9c2d484b905c61cbc5138a23172e2d7c0fb93a902de05f40bf81c923ae213442588c7243e0c8cb51823d1bba568c3a09672a7534784345869d27520aec1129511298107e6af796c906524f9c2d484b9051a0b8c397870b144e288c6758b9715c21b1cb538357014a213442588c7110e487cb5183251bba04c43a0850109f60f2c1e98503010234b40fc82990dba3804b1d8ea0ad971b145bd56c983ee0e0a8e6d1cd0705483608e920cad8f1e4c6d653a18c1a4e8442356278c160e84b1356c58af615dc54456c38dca0c62988c5af26215b063759260ad7f0cdc0b28318abff05640a055efad5a30da81ec32b023a0d4c81e545586ce5152906d20d11b15156391932923061e1a989c5632bde57fca2a46418b6e1ddc3209312ad631c2cb5856b3850e5aeab56d6ad1b894c4e30a9312ad5b5ab464796bf05c61dbc397870b0d421adc35786b5169e2b2c1ab96a7050a21348fb924510ea20644fd89fd19b236e4b59857922c2578c305914f0ca20e84207820f0dc6110421f887b896a038420684130f3a21ec24756bf991e5ab49948acb17ce0b8c385832b06a6047417f882b171e32368c588d8962b29dc58a8c8cad535aa43c156bd8af62b2ab45c32b27c704741a982fea7c30a1c171872f0e1612bc470884b23ae0d140ca818d2d15183e38593e283d31dcc1a886ad27c2183c30881e91d415aee1a296b9a3e61df2b5bc82d05f9191eae08646abe31c2caf856b580ea0b62b59cb4f014a2b2ab58c32b05ba0d849ac56af879a0e52b56c7931b855aae20394f8a6b74d6c47c46418c820b9c8f383d123194c4e25c9312ad531bac2a556a786ae5602b4fc23f1096487c19147478ac61d1ab4cc11d28e1562e48387908f47047442b969883d31e8c0f452fb91f223cc470852925f507a63fe81e783ce016c0f451c98972154cb4f91c88c831d042db84b90a0213dc320813d2b155a8e39796a2ad4b21441a656a3847e211c3a58322a64b458c296932506895a868eb9215108d5a7e20f858ead3b15ec1ad963ead370a1c944545582ee51541a6569990560bfa14cc773050a0a62aeec41f0b06468214cc40d2bb90a3e147829911395a5e44584cead2b23843d6867f0a815a4e16f8302ad230d9c8ce4c5b84324cdc45dc8bb06052c5658a919f18b551c616f828504320d2ca388302ad1f08641ae902aa8ef51dc0d7568d8e5a5a2e38584af0a125a2642b92068f771a94208860b0ede1c2c36382870f76233c3a488b5229d5a1e35b8788ad0b1a9c16f8351279a)) (q (ReplayFast.packedGroup 6 0x474015865b2b7939160bc91f31c8a5ab46f5883902f22b8c08e8bf50ade20c444595f11b5e57746c84e45a3e620e4195870b02f21cbc3a182e30ee607dc9f08ae91b6a04745fa857f27ce16b441582ab0cb636543008165095e39129f0c1791b5e16b48e151f3907205e439787730e8e2b8a8e1c41f0d6a160cb544839907205e45fe4839a7c2470c3cc95ef03ee05e43a18daf15c64f9c2d6835b27ee20e40b7836516c20a148f99354a8eb228445388e123ee1a041a553e182f24f2c6f553d1916e212cb4a884ea78b09dc18a53a9a752157c2bc8a58a7532edc2b18a52957735dc2b18abaa74b01f49c6536184e60e0a9a3c72325054b0635a92c0a67f4a9c5f893338e464f42989c16f2c59139e024804509cd4c46357965ca60b0e8493a51f3a3e622da3d8c7b122c14b1e2d484b9084a45ac9f885f5258d4b26ad780b908564782960c36727494abe0b791671a5d4a2e2069658a4eb1224ab152638ad633ca8e1c1790e5e0b8c1658ae2a07b212c1a54e0185c6493a6a7c0f926c12f3e5e78b4697cb2d341b58be48a271d042894bcf86d62f825ddcd490b2e35425a5cdc30b2e36b21c5c38b0761150e8b1889f0a8527be06380f490f7163cb3c4833831a133a3ddc14b28e91d16a88847e8e1305dcaa94543a666150a307c6a92c81103e30586a5081d129e21285ab0aa5103e3b986c7050e2272165c17705950c962b5856f15110b2e3b9870b09624c4a11ed28b0f2107e672485a3094d05e60bc87930f2e07e4b568d5283f305e43c982e315c207e46d68177047a33ac16587930e5e213442591f71662231c90f890d1b1e392469693111bba5a8c5cb423d82ee05e43c9823d0597475c5cb423d8f2605e442787ad2c2635920fcc1790f261e5c11e853503f235920bcc2cb265205e41928aa906ae567a192c2cb26521ad411e87970e464b049a18179233a1cbc171870b064a0d5c5938b47238a57da165c1790f2e0b2cb568bcf06a62a8a165c179268e08f40bc81e90d6e1e242c09175233a1cbc171870b05960d4c192cad115122b143dd8a4a85972ef453095f917c107a60f48af906a6291a0f4c35106ae29820bcc23d255e05e4391932926861e1c2aa86b50d4208f48ce872f05c607a45aa8b47164e4714acf87092bed07a6ac0884f0f5a07a46a48aa9207a32f20f4d58105c61dcc38581e9158a2b4454484b10e8907a63859581109e1eb4425872f05c61dcc5a5870b2b02212c443884d10ea49143cb8cd113d636844f783a10f5620cc052914f0c1e083c207843f0882194443d41798f2e498c0bc92af047a46748ba81e92b3e1e242aa8d491aae32f4ad0860b2b3a1044acd8b7e83d307a411e917502f24abc16588d914964764341828125ca08f48ba919d17ea05dc417924510ea2d1c6688da10d6e15e493a42cba55e08f48ce884d10964914443882d17ea2b1456892c9151107a65e9823d22ea4abc8ce872f05c61dcc38581e905964b94530817717c10b2e42588e109622f820f4c60b177629720bcc23d233a1e5c17195811a9e560442787ad255e08f48ce82e322ea3804165817919722a9481e8d4682f30b8c39795811096487c1958325008a1c3441682ff01f200d4165884f0f5a0a143cb823d17ea2a1456084112bee12c445c81790f1e07dc0f44e01ab02213c3d68e0117a2295c5da8bcd0c16470a700d5811096221c42692451c02297452c8a53259312c42af860e9c030a3470052c18f0e160493152af847a1e5c3d49263ad5a35426a7cd4f05965ab45e747a98b5a1ea26a7d6ad1a9d1ea62c087a8966347dc486884f0f5a12dc2d087910cf6150a11ecb31047a1e4c6b2520d8b2e498a8e2cb4702ee291a81ec56702ee104481e86dd0a812cc611e836716621c345e95193a54e2fb2598c3690f2e08f459891931aa1470e2b3903d82ee0a143b984110d5a40f28c9c367047a464c5e9503da07a1a128c9c32b047a0d3c1718b371a922aa4ac0884d10960b2c43a882d1aae0bf439086af254e082c94185550c5e32f41cb84110d5a4cfa81ec78f0a7d2cc61b48797047a0d9c81e84ad0dba354411e834f0b0249e49538bd316622cdc2c092a70d8a08f41a7872f05c65604165884d23ee0a644868cb90c224f9c69c503d8f2e08f46a8834f06ce08f42c092a71aae2cdc8c98bd296630b8c5988d2105965602778c86d0e924b023a2c3a10e892d2e25881772bf9144e1e985008597086435394fc847b08f43cb96ac847b0d3c38587930e5e0b8c3b982cb047a2d2c1b28dad09622b8428981770ac658025a5c23d05961e4c39787732d8e2b843a38bfa8a274b94ac0817716950c8e2b1963c847b0b2c385834f0e5e0b8c3b9836906ce380481e8835120a3bc45628a61148e12c419593cd23260c8c425884f15a207dc2d9823d105a238428987ad0e421abc953928f05fa19fc56c8555041614ec365862f0b4254849828ab8a07b0b8c8b196652b0212c45214ef1958a2a64724c6c50b461e42700c70b0e5e0b8c3b98e011096213c41687ad17ea2f8425881770ac657f2700d2e52b0205dc5a34bdd83ee180a5ddc60b0d022f7cb118bba85971e4c165870b069e1cbc17187730b020da41b392a717ba49e4b1884ad02de0d1c425882d11c2182c5688bf517d92f762c09609254e0b8c5ee93e9235605bc036c68b068e1e0c426884b0dda) (ReplayFast.packedGroup 6 0x10acb2a56578eee595c2a956e38e621e42679c73919e55b869e696dfa2ca1842961c4b12585110636e86d10dae1b7c476443b888219dc21d466b8c2a184c33556dd86b21aac142884f11fa15a40bb877d0daa0d2a925c6d50ef91ef630586a5081a1ef2161ce01047e492c16156db84ee08d28eec529120214fc29e867b0db21e42360c6c123b95b662148394ab231054ac856d78e32047418156d58afa1aa495656d3811a00c2b0fc7772c3d5a1e1b496869b8f1b8436c885122bd364eb238dc70a0a364ab68c60f007e00f418d545b892e516a187c60f062e0c3c18e56cf8ac20d6cb0b528b8c164a2ab66cc4900da3272328c39f0ca2187ab4dd69b11e55b2e1ad85752d755b1e2ba956cad8701b41ac8b0cad830ff41eb56bf8d8618d2b4dc7732d355ae62bf841f2d46117424f954ead6f1a1c23c56a3883e15fc22a4ff380863fca391d6a31acd183e3918c4b0c1e1c8cb4fd69f1acd5ab62d886eb0dca147c09e84faad47312cb4fc06d193d4aa639692a89f273e4c0cc8f648a271b2c1e98513038e120ab08d6111f655a5e1fc8604ad2b32240bc8c32ad171bac37294b70252147c27d567d81c2036c14e56738b6213dab2ec41f231a4782b2cc1791841591e28795ee8e47183c3c9860f0e46590664e8179189158ee62f93e718fd2dc636286c716e157f61b282b6ab5b1b1c5bf5103a21e3fbc1609102a7af154c2f68550955758ec555857d197d3efe0528fbea5170e84352856b25154cbe25883a10abe134a98bc5b308f54c063b786c5081a22744268909265e0d12945c48925151c962c794e48cab10442af84b10d4a0e843b7860b27b622e489688a31142491443a889d110e453c21f84390d7e134c13183f101b6054432a471f87424f5c98f460f8e3e590438f95fd26021c9438286eb0d464c5c6d5860f084a16ac8b485530aaa05bc56f8c47193620e61ad8838a3d31dbc171919123b1183e38f8d2b172a326cafe86c50e3e4c046d593170e4a1c8cad6876f0c161c14375828723d2363430889090c1e477c67451e98c164f9c674857723d22b7a980d5fd0e0a1c8c38f8c9b1bce358c62384b10ac21cd4171930111d956b6ad68d68ac831c8c6f3563d8afa47a2b1dc5770af62a2a91fc577229e48fc3be55fd8e3e37a2392c71f0e4a57f46e9562d884a154ab13c41f0aa54cfe0248047267d582601a803909a9581e1e68500abfb1c94afe8dd6ac03158456055fd8f261c8c3928dd4ab1b1684ac688d0abef355c6b1864b1ab957ce03e807b0cd21da29a5c34f22e14ad6244840d25691ed645c88a310ea10441d086a5269644b232ac7b50ca94f6e45c93db263d57a623c95e787f60f62a8cc4072a3149860fb8600a3bf16b493044018802047425891deabb70b7438c88deab7b05a404083fb080a11eaaddc7652b47101c949559d804e00ac0c053b18fc6203c9d855638e0604442a38180aaa71c6c3c15523855a55d2a7ec4110d5a029421e83e926a553ae7c781a5203145fe05286ad22fd5306b4b8830a7c3009403a812aa78b22341af82192d6e23e2912c4b70b3e48922acc57302ee10442ac853f0ba206b29a9c56726a548ae91594be874b0fb41d25381832e576a968c0d525a101be033806e8c231ccc308531f8e2a4c7a99fc7312cf94cde2d49380a29f1c548a753058d4e4cda978d1af0102012c23d448186521202974c71325e14abe19a93c4a49b01dc33745598822156421e4fc58d4e4cdc10c924c9c8b192c6eb4839ad724b92036c06d02f220e4395870b15c633b41ad86a90efa23cc8c58e0117312fd62448d2c85971a94982406d82f201b41658dea8c830d4c1ab8afc85975ab428782cb107205e439782e30ee60c945718ced25d24cfc5b082850c822ff45fa8fc5105e20ac6c8887523164624957834a8c8333b45718b61014a28ac51783670e464ca48ce86870d16375c7228641095e3642320c7430c8247849e086652b5e192c7dd533f82f220e46768ae30e160dac9a18bfd0e4204745fa8dd710620e8444584d4a5d30d4c1ab8bfd06d62d827e2c11d17ea58bcaf8406d80da05e46f54b439f8a439481381a51f3501b6165858125d24f4438581790e5e1d0c17187730f5216b41b4854f02de01b45a19279095a2d84142834b109620b44708bf50c164cfa036c2cb0b5a16042a7816f0f520da499992e92c124a9c171916b00da46aa9e8c17915c54ba6165834f0f5133ce171969f1c01335639285ad2c121534af3822923190b2e16581791b5d0b2e171872f02f21c2c41c82cb15c633b41ad8cf297cb2c8c1b58bb6859705e46d782cb17ca1c2c0bc872f05c633545718cf389621dcc0bb961325d2563a66ac4b110721c2c0bc872f05c61dcc5958a8f050a33540bb93d0859705e46d7883902f21cbc3b98cf305960d941b48ae90e8e3002679c77319e62a3c1b58747177d2f9641c81790e5e0b8c5f293e1169a0d5c56453e1a7c20d3c3b984b10abe3914a60835716c14f865958357151d2f961a7883902f20a349f082cb159236d41a98be4859705e439782e30ee612c42af8e4505965306574919d15ad4f866798a8f06d60d4c5df51f38aee58fa778c56129d539163858e44894710142514e458c16589c1d086a51de120e672287992bde20e419581790e8607dc8f982ed1b5e2b8c5178a2b2c0e16b42bf93e70af6)))) (q (q (q (ReplayFast.packedGroup 6 0x4742aa820525be3274b6a88fd0fea06bc0528b17014606ac47c882d0e2216fc29a81fb044e0c3c36684610b4e22ac45488030fee07ac0308153043a0c12187cc71180e571cb5888388453081464e89951322327c2c895a50452319c2d28c7f2c76468425c93e727d229e4345869d02de46342be830f18e233545d892df28e60474b6a904b11fa0db43fa8227035e026c1b882b8861f4fa49f391a12b4a325425c8995132231c41c683a1061e59543a0873f193220e4332864b22890c3e6388a79176251ccb7742298b2256941028c9d132a26448b4963118e212b48c68a790af608a45d892df28e60474825836d03ee0c3c64a86a325760e5c1d08c5f0d7223d2187d1690dd6089c359862b0c5e100c96592c484533274638963114f215ec4ca89912b4a46340bf871102de45a437e86f30e021bac8b587770bfe08a4187834f075a1a8435886b30efa317c58b88fd014a07dc3fa81af022e0c6c19c865a875b08a48b5916909821bf437987010dd656944ca868d2b6e0eb49db45ff993a31c4b188a790af626544c895a5231a05fc8b591690dfa1bcc38084250eee32542ff868d162e2fe447a8c5f2b5e33a2346c7770d1917fe37e86f30e0217fc35d868d844a0d9418745ff8d1a1a1c24a945b08f246d422b4205932a327c2c882050b0256945ae8c7f0b4a319cb3c8c7102fe17fc9138bd5192a34ac1da86b517f134ae58b8a792b86317cad7857919d30e847df4bf9876a502c24a95e529d211ea5eac581244e49e426086eb2b4a1abcadb96b9075b1254af283ad29d246ea2ffca7918e22ec4a39811d254e31c464a8bd5076a502c1d984950bfd2f56ae18c5f0af20e848294b5d840a160426b93e727d246acb1d8a7916ba183cb56872117624e5464a8c71071a0e842bc96ee96bb160494091aa840b323c2e98c9f0b3631fc102873f0a271e5c41c4205993e166c63f84b90b3a319c212859122ce144c64c8991132a50bc53c95dd18be2dcc603823f039206dc3bb8501079a46343cb88390e361c0c9a18205162e56bc0528f8a95bf0144a9d483999361e846d582ab1bd220e49698bd50b2216742e985c5238634ac6b18ce922ce05bc56f8dd316ba0dac1b48bf928e604741a981b72035374e1ab80a51d422cc25ead2d30f4236ac41c84b91ac62f54674858322ee49ac93d9667254e5a1c0b7834f0e0a2fe456f8dd32d322d725eacd6325a620e43d08dab085a2b7c5ea85b522ce3ccc5ae95af06ae02947dc836717f251cc08e8f6c9e6720e43d08dab17aa459c2da92d31ac62b7c1b5836917f251cc08e835320992f569698d6315be10b415585bf1a5612842448bd516ba0dac1b48bf9023a0d4c823947926d644ca5eacd2b081a0aac2448de90d8a10b42df84a10f4236ac56f88390ee60a14356918910e2233c2db8f2c859715ac16548399bd20aac41c8d6317aa1c5438c8dd32d222fe25eac7a11b562f5456f858319d215546c68d63095e0aac9a7905d2496374c3579329233a2fe41b4811d16ba133c444887523123cca925c7a11b562f542c18ce90aaa36346b184af05564d3c82e83a10996222443a82cb1e6716e46954bd595be0aac6c6934f0b7e13e46b1856f17aa44e41ab83532dd92f5615585bf09f236349a78d630ade3ccc2578de90e661dcc9538dd306ce2f545fc82df023a5a2282ecde9055636342cd85bf09f24d3c969924b25a62b7c82e836706d644ec1ab8b5ca0bb2b7c6b18bf928e64172969cde910720aaa925c7a11b560aac9a7924b0aa61bcc3758de90b363ce46b1877715be4d0c5ae835722760d9c5fc810720bb047482e524b8f4236ac1558425083e34ac67485bf08c2166424484a12295379e25c84250a252e56361823f058a18e405e966e8f432b7c64d8177055637a42cb92f71bce1e8445391f715be05dc5988b5d06d62fe4384c2df0e112cc61ab92d290731e546f347a185562b7c2ae93211ac50b0e36182c2855737041558ade8e0f1ccc59842ab9bd20aac6d58c9b02ee20e45ae870719d210442b387a11bce0d6c3548b950882566a3d0c2ab1b56104464d8369233a374c5ca860b0d4a566a383c83916ba1c1c6f3836922e91c1e1558dab193605dc2b4835b19361c1c45387ad23ee23f41a483470cf2492a383c2ab1b56326c5ca8287069247dc47f8d630e0e1e8241cc2ab1b56326c0bb938d1bce15a43558838a71b0a141ab82ab1b564e3467496231ac54e361ab82ab1b5605dc2c2934725064a9c5fc8d630e0a5a646e947a38ee212c438c87a2988f1aac1b1877c85570aac56f85811bce326c1ad857f19d21aa438385550efa23cc8c58c471c022e52155c5ad15be326c15593e7238636346f38d6306b615ecb1f8c4685574e3464d816f15be33a41558de70d5215f46f388398e0e20e2155c2ab23561a2c674938d02fa2b7c95387831ac6374c1c6860f2d1615e41d08bf92ddf047482942ab99d24e340bf8adf2b4a0aac2128d632de2379c95396a9076a1adc05c96eeade32b7c6b18579271a326c0b787070d5220e641c8c46addf15e495396a91ba61adc1d08fbf16b94e369f493f72c620aae0fb86010c060aac202938caddb2d749138bf88a87168425b8b310a860d3448296eb8cfa1e42aebc4b72bad5ba61d09044a8ef51dc1a556e787f20f62b72c2df0e265aea360c7370d81595630787770d2e) (ReplayFast.packedGroup 6 0x185430c9406a7d3185430b83d90b6a0f5a6aacd55155e2ba42b68ace9aab4fa46aa857b1b914fa62ba856f1ad94e361eb8f10a6c73c4430e8ec0a6b73b142638e3ea6af513c71e534f861650da9a6c4c71cbd4d2e82e8eb49b5736ac77452ff86de4bfa99cd4831d014bfe1ba92bb0672514c30986990d121ba43c282b7245a3af45fccdd717f22ff2916d22d1bd530966b0823f18494b4e30986152b454b1e309861525254b165b18b1b2d862cea95dc6150c26199294dcc1b198633c40368c62a5134a24652836314f54a261ac835715d1207640e829ea5034c14b4093cca45748ac93cc197030a38ea935c27b0cd5326e3098619193510d670384351e25411e9169047180148b6916925f86be0d645d9524b9bee3a741498e98a48f0b0474d523f84e2093a91ace991d3e0bd4751522ba4be38f2913c4090cd5489613082651d71487e37886e90ec9480613280dd05a546d676686331ded454622483b0a293185430b84f307b1451675b861d1da115c62b6857119854176a358e98a0a7011491850479bb208645b24fbf85f23b12799c0c908fd3a861b282349bd31d9433242fd85be0d5417e4dab9c86131c7714d638de21bf437f86f70dd206f40db84bc9a57184c30a8ce980f201dc3344cd58c2a185cb6042a78c2618641538c9b84e608d25fcc21916c12f56763861d1e2d2e5634b86130d12185c1ff845b88b60ed25aecea71c0e3a2406b814d245526fe3b2840924a9264e3b3898fa8be20e247ec10b29a5232637886130c2a1ba4332827111912356204866891934a6c33448ad8de21ba43b148aba8fe3b72448d501080a12a2436d3391acd1e96203866a8d3b1a742f385e522911aee41c87992ba11a7687085e121b91a3628e934c8cb73004574811d1ad918f620292008c570fe404045ffad8e5534ab6856f1a95142eaf78dc08a0f1a1cabd44e38f2e57bc4df44018ade1002217c6b30cb255f2215d35b0ef9104e24a847a87ab12e49fa43ad80d6019c29543998cb232621c6d5a5231a569a182c4b71186232444f8891244a175c27142c982d614aa14ec03f2a1909be1fd940f09e600b41ea422984de092a10ec21d0b3616846cc421d9af6165c6b9421187423eca102c11d1ec507fe02680510a010466351871d1bad027e64f8205193a4cb41028c9d045231c4388857f18be1aa42aa8c9f0ede027c307821118fe1ccc25787931936046464a860b074207fc922931f229e082c324821d0efa23e444388e109a60b6c08b9246843b183c1a78339278e1d8a0ffc7110d521dbc44488fb10da134c3be82db022e4d2a08ccc9f040a3274114855514f215fc62f8c71013e183c1088c7f0b4a1e4c64d8c670e221aa44ca89910b22046447d93550efa2c5c1a792ff0d6608c496b95fb0672100c3318695278e1d94a7b95468233327c1028c9d0b7e08a42aa8a790afe317c638809f0c1e084463f85a50f26326c39986a90ede21d440c88c703fe23e408c850709b2142c10e92ff162e0d8c05282c9087a10ec34183972b6a45820ffd355162e4bfc3248659180e2dcc4238c988233206443a861b095e0bb438886a91326263c4439235099e0e5c1cc839d0232046c96b8b1706c60294164843d0d0619fc2099161053a238412f81ff0f4a087a164c993131e2dcc141829d2cfa0b249204211813e081464e8c9f262a0c3a04fc205193a08a4638857f18be29e464f859117624b7cb6a88f9105a027c1088c7f22ce4784182851d061f1e4c41c4305885610a434e8bb1023a1c444ca8991180e4bacb5893590606326c194820b266e1cfc09f93f300621da43b2863d0dda0822108c09f040a3274114857f18be29e45d896d511f220b444388fb118e31c408e92df0e221aa42aa8c9f0b4a12bcaf88c672576133c64d9387072e0e8428184d90dd61bcc64a821d0c5a1d9c10583290609027e1028c9d045215fc62f8a7917625b5447e87f511f2221c47d88c718e2047496f87110d5215544c9898f193e05bc0d780a5162e027c64a86b3042231fc25795f12576133c64d839709b21c748bd821d8c92196446a8c98842308a42bf8c5f14f231c45d8811d0aaa081496f8c9d2daa23f43fa816f035e029458b898f1326027c64a86b30a8e152464f8591061e087204fc11d2daa23f43fa81af013e028c0d588f9110e23ec92287110d520e8491f931f2576135413183f3042212cc25a838c861f029458b817f02fa5b5447d86a90ede26544c882810d2a0a245b9918d0d8e0c3c1cb842f072a2274ae0860d19310c3eb6a88fb118e208447986a90ede4aec36c86dd2512319c6038de7172a326210ec4d7045215fc62f8a7918e22ec408e8555040a4b7c64e96d511fa1fd40b781af013e028c0d58991132a50bc2a488f9110e23ec92287110d52264c4c787770d3e0c3c8c681fb043a32541d0923f263e4aec26a8263096612d41f9838d82aa4542187c2290a921ddc4c88995285e1a7c2bf8c5f14f231c45d8811d0aaa081464e96d50a8e23e444387110b220c3c366874107a24fcc9b18394861f135c114857f18be29e46388bb1023a155410292df193a5b5447e87f502de06bc05185470a9223e490f882d110e23ec46387110b7e327c29a8461258e0f342d38c9916e60e544568731180e0e5c9758847047e13541819357064d087630d82290afe317c53c8c711762)) (q (ReplayFast.packedGroup 6 0x4e6ca5e81451d1223f473647e1852e531a3d3cf130c26186407080d501b63b8c7158e0725fe3614a1d8f031d7e0a34a63464d87be193231ec2631e3503be9fa8ed10c7a39b40a280ef006a011c3f090470f660dd43d38ee2a08f39b430a861707be19344058c3f1e360f9c78883d909ae235a61fc27d0ebe1e92405c3df0de21bfc37b86150dd23c541f29461208d193630986150c9a3c4a31ec63d06ea3b8a31ec63d0f4f03743d3463d9da2096402380350c7a202c3d9463d8c2618541ef956d0c79202e0a687a786ee3a9a326c3ef29563c543af94f881df184c30c805d04ae096412e8ebf1dc63c6c1538d8525a603bc703463da5263c6a315c4d70c2a185c26d84e11e2a579c7884247808e09743d940ef9e06068c3fc80ef04830e0475340ef83ba51440f640039c9e313c76886ff0c2a1ba41948003270a08fc75f831b05f2297a04cc073187d000e12d80470c261864a4b803d0c9a02649fc92ef0c563a9c07781612a26091c3d3832f1cda20f442187df1016090400181fd0f723afc1398d851c0e033c715804b184a18f40408e891e2a0fe4aaa8f108c57525c04c92ef27f2193412d80470c261864198883d1086202c120800303fa1ee475f80d71b0a381a123d49702b2013404c92ef27f200f412d80ef2a261e9c1979199107a3c6c4058241048e07f43198ebf1e2209cc31552ef82a605247538e6d02064ef204cc64d292e00f412d80470d2e1a643098619064239b4026810323c6518c0e981c901323a9c7158e891b0a054cacd94d7295a4bba3d3cf1306521bfc30986190dd21e9c17694d301b603547038e2b1b0a4bfc18b464da92e0ca437886130c2a1ba49fc953b1cda0c84ad38f1b0ec630fc3268c42ab4f0f7c5fb553b87be00f437886e9009a0564ab68f1b24d64664ad38764a92f0ca43098615270a54ec1908e6d292e0f7cab692551e35569e8a48f1307c63c42a4bc329270a54ec1908e6d06f23a9cacd8e4f1d7e0be40a7949704b6011c3dc88432b474fe4199559b81a2074c715557b8c963c6aab6c3df289e0f9caa3d1491e214e1637f86e9054e0c649c2553b9c9e053c12d8ebf03fa0be4120880b107a0cb23d3c25b270a3afc0fe8241101620f43d38ea72a2654ec727814f065954ee9c28ebf0f4e3a9ca89825b03fa0904405883d231e39b40a493f9065d1e9e78980df02a63afc0fe94ad04b6011c120880b107a1e9ca5594ef0661544e17693851d7e0bd4a86c37f1e054fe69fc94ef8e8649ac204874d1e29534e789825b008e0cbc41e88431016090400181fd0f723afca5583e3007e09cc8d78f10a8c70c840de8e6ca877022ca0153f98e963c6a97fc08b01694b16744950b29a54a261538c9b1e060a340ce80a6a47f021430a861729de544c789846108d6556c788504787263c42767c25b06420902765c0d101ba3892722c8390f2e36e26edc30f1ba9374637886e911921d8a039c64b107101c603980709b7f39a40818e429b5311642c747518ea2312a6b0c6970d124fe422c8017016926fe37886130c2a1ba44df8762989f185430c9598936f26dc74f4c25807a186430b8093020a00c25cdc6a31bad01c6309861500e219a25adc2e3050a5aea3a8c7511731240e8c58902943f074c08a4a1d8c2a186491f4a1b94360d841a98ca494372ba41aa8a7a9433399c73c86331cdd26dea1d8e9a8ea31d4464f48eba8460194aa7475191d60a1c17186150c32094c3a88613136e0d3c927884d248a231c4238a19143a374450f8de50e1e1a8cb5d86211436187c76683731d36054c2ef8d6104c20dc41cf92311d95287e344934126522d6a50dc6151436184c6e88a1f050e0b8c30c86170e1e1a8cb5d8555173646348e84b9b8c2a36a42b08c24936f1bc4374875117361d8c3b28409050e0b8c30a861904a6184c34487851c8a5b241c18169038207cc0e289b7047e37446f28dbf15ba1c3c6ed49b78d1e1a5c6278e231db600fc14e82771da6120c040846b136d391637486f10ea22e6c3b187651bc710245fbc6150c2649525adc6130c2a37445ad928117ed2e6e30a8de3173601b46124de391d6185430c82530c26199476e4ddb8d465b2a627ceb70ea21a6437f86130d121ba476782b7062e411a475c7510de21ba432487631c891d461ba875091674a24524475186de4bfc6278f0f0dd21a243c292c50a060ca434c86130c2a3bbc6f18339066a518c15b820b1bae37ac41c870f0c4222cc4758c4b1bb61d42a31c6130c3208d4764829116c1378e97f8c4f06de3c3c37486890f0a1a64309942d1d920adc8234c4f86de4fd434c86130d1218545cc83751c8a377c6258339047e50b475b82b717f12e6e6f18c4f047e2e6a962d2ff0dd21bc43b08e451e7a4b1478d944507fe3cc42f08c4b2d3e0aaa962d2ff0dd21bc43b08e451e7a4b141868e5f098e359a962d2ff27ea1a64344924928c64b141ba82b6a58b4bfc9fa9249258a518e97f86e90de21d847228f3d07d600e49fa8edd008e0dec1be8eef1d6a518c0aa9230a58b1ba437892ff0ec2391434487851e1e4a249628b64a9a7179478a5463a8c63cf2a3fc6130c2e1ba494183b4a8d751fc78e5375a8d63aa2722c6130c2a20e47228dde87e74dd41f983f11e514dd69ba8f3ca87b184c30b943ca8ff3cc43198ed4a8d73a6c3198eb4a89f0fb41f98f14a7eb) (ReplayFast.packedGroup 6 0x3f40ad88430fb208840038e2b00861ecc40080a71d7e0c6c17c94e1023e3a2407b800f0436087c07d8e0705263b8c52f8003065e53bcabd40fb8c32185c01d96d2814f00847898221006a03f40388ef5029e001c71580430f66484c0ad87d9009a045c30986190c2e00fc9c28ee3024a0bb408f80f7001203ec0188e89011a381c053828d237e3b441608a4a824b01c408b93851dc6010c77a814f006a184c30c831f04723b4414682ce800f0084789822102b61f6407e804d00e23bd40a780350c2618641208ee3000e3afc01f88fd1d1203ec08f82ed05ee0c7ca2982391e063b4478d828d055e091c70392130249001e0ad87d904823b8c0108f13044203f402680711dea053c01a82f929c2047c7448007001e23f43d9803b1002381c149821a848301c477a8117270a3afca7081c71d11088606a80df1c5606ec753415b80423c4c402815b041f03843d3820f1dc5056e01a80211e2603f40388ef5029e056c3dc41e3aa22381a0adc0471da201c477a861302b60c7c75f82f91231056e08b86ff0c2a1ba48d3831a81fb0f7c1f783e32a8e3c52010c0710042045c37f86e9063203f41b98ea681fb03f474480fb00e23bd401082ed022e1bfc374831b029e047c3ea87f9270a078a010c0fd1d1203ec0388ef5029e008408f87d50ff2056c753822103c73b8c06e81e2844301c407e8e8901f63bd40a78021023e1f6c42280ff2b45056e1bc815a841f313c768415b82b63afc07e8e8901f601c477a814f0042047c3ec87c31dc6083c70382930249083e771815b1d7e03c407e8e8901f601c477a814f0042047c3ed88450fb21f4c07f8485006a1a3c3098615044228d448c8a5f14ba5614a7491a90482083c2268e2b0106113c3ce8f1701a6296420b8a570f7214e426283bb07120fd2110c15b1d7e03f474480fb00e23bd40a78021023e1f6c42287d9100a03fc30a828d04424db47688a5f0482287478d424180e23bd40a7954482b703f474480fb00e23bd40a78021023e1f6c42280ff28a63c6c3a58332824b021c06c80a6804303f474480711dea03fc0a78117006a1bc437e86ff0dee184c30a86190c2e1ba417c82f71d7e3c0c01f9385046e514c0108239063e0abc771807f1e360a347688e0701b2011ca5e87c10f6e4eacab68f1128da12f207ec0fd036e3a9a07ec0711dea053c08b80fd01ba035c0688ee31c0e38ac9c2803b2a46012c0e788fd1de63c64736862b1a9d03f60388ef5029e03f40f140ff8c26185412a82691e36101c33440fd80e23bd40a78117006a37b430486130c2a1fe43fd87fd0faa210441380fd1d7e4e14771826501fe0bb408f8333000e1d0c3a587b71e360f7c8de40ff80e23bd408b93851dc609940a780350c26185430c861728a608e418f82371e360a34768807f27560b3478882c107ae11d471540fd8ff621043fc88010faa053c01a826105f2049408f8333065a001c00780ff01fa1cbc38587b70436087c42b86a7116a1942077c6130c325b6c1b2945280e303bc90982d104823b8c1bb8ea702b60374042807101de484c16882411dc60ddc753815b01ba021478d8939126e5174907919a80e3185413e87a5080e01c48cd93f51266246c768823f1229021607680e71c0e38ac9448085014d09061f2824102b7056c16881970336381cab98f1687cb056c07787d50c2618641f28e07007602346c295231d7e3c0c17d83811d4e053408f80f701f2478c0268e6c87cb03bc909864d07ca38ac04280a7051a326c3f08ebe87cb19341f280ef25de3afc1c08ea7029a4e6c3f0c29727f1193606b82408a231444aa443e585da50b475f82fb27f1056e1f28ea701de484c744815b1c0e062c32683811dc5193606c928929790f96744815b1c0e03bc909814d297e287c94487e11e05056e74480fb16ba0b4407787d502b63a9ca44814d023e0bb4a168ebf07ca193413192d31e350f9616886150c2e0f7c02f83e5187e3c6cab683e7208e3c443f283d70f9a118423a93791c550f96076803b1e2a513c40583e51e360574788827d235d2d7602393f51da1056e1c08ee302b64e0c50fc0fb01de1f540c6811f05da0beca168ebe82b7059c16880ed007603bc4008151028a3c5473684052366056c76882751d7e0df47818291298d193674480fb01de1f547539489029a047c176942d1d7e0bec781864d0fc30dec771464d806a3a9c0a680dd2912234a168c0ef1002045c01a86fd0dfe186430b93f51da2011c3d387e11dc609641bb8ea7029a0b441608e2b009650ec326803b0116287c018464da8760ddc9fa8ed10fc23b8c12c80470c9a00d4703928916b950ee3f08ee327ea3b4401a804701de20043d3825906ee3a9c0a682d10582073471542d18c9a0b429c1c37d1e054a263098619051a0a4c9c18ebe8fc309043f08e2b2876381c04280ef10024fd476887a7008e19347899213006a053494481971d7e54fc12b87b70ff61f2c061848903c950ee1bd86190c26361475f93f51da203bc40087d51e060beca63828d2806023474480fb031a047c0a682408fc303bc40093f51da21e9c3ea804b25de3afc1c08ea7029a1f8401d808b23c603dc97f8f0305f6066408f47e1a7ea3b4407788010f4e4bbc75f8e070fc24fe61bd8f02a5df012c13c80ef2426184c30c803f285a08d46c2830905da0a347038f030346))) (q (q (ReplayFast.packedGroup 6 0x3c54b2383bb001e02142a28e890006393ca5b8e6d09ba2a7c69b81850bc6083c7038f1307cb11342c743bb9e2a000c727803d0d2e1bf430c86171e2e15442ec89c123190e261978ea7010a003c9f4944107fa0fe478a8f1b1e26178c050432f838a003a17bcf15080a52ea050c6130c2a36f2042c0a10ea202143cb8241abde2a8a042c0a10ea202140018e4f04821e5c17b8e892a163c540018e4f0d121ba43c2874d29e63bd217bd5ef02ee31b2168c10323c5090612080850aaa03ccaa642478c2618545434173ac1e46a2050c0850f421d4405082470006393c0b993691595091e0018e4f0c2a091c9718dd11da252dc77a8e6d064229a2123c0031c9e1bc437e86130c2a1ba478a93030eca463c9498e6d080e0ff47898f1109fa178426e8ab282e71bc409292588143000c72780a1115a049404281730483162478b41738aba552a092c6890dd24d3c3c240a1810a003c0018e4f0c261854a1a80a11e2a1024971866924aa3bd46e8825504ee3b8c7688ebf03fa049471582c1014e05241908ecf0662204442141258006393c6128e8902e6075473681490642545a050d435010a003c0018e4f0de2184c30a86e90a061d94949840707fa3c4c2f080a11c5630947448177024a4c0c8c741259e22140c37886fd1cda13f426e8c7a81431bc434786970dfa02f423e85bd2606463c27e4085810a3c5c2c486890dd204943c2934106ce0282092c0851e2e04941078ea70006393c9a082411c0e5264a3c8e8906ce0644781420fa68207741078e0728a2087e2269584841f000c7278185258904960428f170006393c10f8e07041e3a9c0ce8124843f4d040018e4f043e3a9c120c0e9235200949de421f93ce000c72794231d12061c092cf030006393c37886e91a8a4d3caf78dc10eca0d9c9b54085810a366c04285fe81e71a24a0d40a19486184c560861914b208e410c8ebe810b1a242aa941a801f1a5c37e8f19001e3c5c2a580851d1214dc0508e070326171455f40a19e32003c78b80851d1214dc34b86fd0a96000c727803d0de21a2430a86190c2e0284025808b29d25444018934108aa040c736862b01e614041fc946c81e735bc55885751aed02860018e4f296e3c640078f17010a3a2429b86970dfa152c34486e903b60dcc781878b032a1dec56340858d2e1bf4007854b0006393c08280852c2a381a042c0031c9e088404d80850d2e1a24007845d1c563c5c78c868f1e2611fc21a85c308d232b2042c0031c9e088471580cf001e3c5c78c80a101e203cc7538ee30b8e067c91f87c90f8e484c3fb808503ca054c77a40a18142101434b8689001e026c22e84aa8143003c78b8f190006393c37886fd1e2a087c2e09499296e3a9c27d819f1565003e78c80031c9e003c092950b014108569a0858a824b1bfc37486f10dfa595c0078f190006393c10785d31d4d02862e58f14801f3c6400781251e2a087c0018e4f0de21bf437f86e9014214d4b2b95731c0e088410a8e2a8443012c612421f89ae136410dc15b1e21085678c86150c2e0854aae8d0307ba11ac78842159e32118491f93930b4d056e30a86172dcd02860928f15001e3c640018e4f0de21bf43098619296e16240ad8e6d101613ec9a08e07008a18ac0a58021139e2acc6bc8b3d113202843dc8255042a08d475f4125801e000c72786f10dfa1bfc374950b2cae0494753820fa8f216249e58586824b000c727815b1c0e0594202852b09ae542c744812501ae043c053415b889a161a092c1850b0e1134703400f801e3c4c78c80031c9e1bc437e86ff0dd217442e48ea71e2a542c092400f8006393c0078ea702b65264744415b8006393c37886fd0dfe1ba40b78125acae049209bc1010c5604d2092c6970d124ef42c48587004a4d0422c92e12351003e0018e4f001e048e0a380a7a96e39b2007cf191e26037c0018e4f03d61fdc3fd87df112e003c78a94db00e3000c72780f7020639b43159468801f3c4c78c80031c9e0fbc010862b001e040c73640218a2a591c28b400f9e32000c727803d0d1e1a5c30a861709ae18ac26c8e6d1e2201341ee8f3323c5001eaec8ef48007003c00181371c0e0494753948903363c5cab98f13000e3c642e8815a800f083c0078003024a522409b8e071d4e066c78b95731e26008477180dd00e23bd4053814f006a086c78a944103963c44a328e6d07c61ee407c80071086048c199944b2bdd086e0078003024a522409b8e071d4e066c78b95731e26178c0ad420f8b7e056e0108ee3024a3a9c06e80711dea003c0019489029e07240e881eb1cda3c643fb80f90c561f7ca344125801e000c0db8e89031a049209bc00f0006065c0d18ea7024b0dcc78140fd8e9a20e2010c00f00060084703819703465434753402186f2003c0018ea729120664a918f02801f01c477a811704ca098477193851d7d000e0108f1300e23bd40a780031cda03e40078e07014e047c3ec8007100a083a053c0711dea184c30c82ed05f20bdc75f8f03055e08e2007c0031cda03e402280211e2601c477a814f022e00d4309861901b6001c08f82ed05f23afc9c2945304723b8ca55828d23a5001e07c80451e2601c477a814f006a185430b87d30fb21f7c3dc83df29560f8c78883d909ae04dc1908a1d1da1000e0108f1300e23bd40a78117006a1bfc30a86e9009a) (ReplayFast.packedGroup 6 0x1bc437e96570d2e1a3c05e847d000e184c30b9597294a3ce479f85d501fe1f44440848b085a003a07fc0d526f1003e79f8f2f1e7217542fe800e800f0eec30a8461239e001c30a8461239e184c30b8417076a0eec74680e90de21ba42288f2b032a063c7838e532b2e058407f8f31080610d43b292ba81ff3ca43a486491e3a1bc437e86e906fa06fc3b38e7109fa03fa20bc61508c2473c2328e8b081611447908195031e3c147288417288910d613e950929e9105eacb8f1f0de21ba42018f25269e1d9c77b874f1071102e309861707690eee309861707fe4542093c1b7024d0ec679f8f2109c239d2155cb952889001e0038f2f08ca3c8a0dcc0032b2e1554681947f0371083e1079426837334340dc835b18c9083e10784d909b639ba107cf1f09c239ca0dcc6130c2a34146838d0d0d461c3c3be88fb248a187c324864b24da0aaa093c1b9024e02f400186f10d1e1a5c37e86151d6638f4107847f1d56473c2348ea92b2e3ab4a4984f709b218146814389809a042c07d420f8c26185c1ff943d07623abc224820e8373000c0dc832f87fe511217bce3d1d5e083e0d28df6837306e40019597041d086e30986172a55083e00180a7814e51120f1c6130c2a34a469181378c9e480a053c4031d6a3ab437886e92886029a093c0030107041404141239e8239d43a480ff89ba3632041d44500e301f4094400f995a159c688400788d211ac78e400381fe001c74480032a16393a003c0831c5603fc0038f17001e16fc03885f10bde51047538f131e220624091953880e3001c0418e2b01fe3c5c00785bf0c2a185c78c80711d4e06240938405026e1184235938c826f03449bc81238f8e048a093c00700e2180c007407181fe003c2fd8070810703fc0038f17001e16fc0018e4f009630947448127010639b409b8f190be23a9c0a381e31c0e10d43df41e3824e1a24003869708aa544209bc137000e1a2434b812708aa012c0018e4f184a3a2478b819303c504de0038f170096000c7278c251d1214dc3448697024e115437e85512a2210d45404083824e3c4c02580031c9e309474480ff000e3c5c00785bf007a040c0ea91e31e32020c0458e07086a064c06d80a90f8a2204a818f1107f64522093c12703a639b2093c00f01fe17ec753804b0006393c6128e890bde3c640038f17031216fc080862b28d21f7c091c7f703cd03fe0038f170006393c09b80ff004a041474481230312064c0ca8ea71c0e3c0ca3c80f10775048e78a80070dfa000c72794b71cda04dc093869701fe04142a88e8901ee202c78b800f0de2048c75385f31e3213ecaa1412789ae137410d41238296003c2df8615026a043c3f480dd11363b8c28b874322b2048a07fc0070dfa000c72794b7026e202c7368f151e2e003c2df8697277a04a40968ea700fa51840ad8f1109ba03fc74485510202062455887bb0abe158453f9347157503fe78a80070006393ca5b8e6d026e04a403e946102b63c4426e81631dea03fc9de8ea71016052c0228f17001e16fc11081271c562a7c49380d10a2104de00380710c0e003a091d45d1e3501c600386890d2e115478b80031c9e1ba408487831519001e00780071d4e17dc09183771de9001e0018e4f00e23a24a858006814f1d843a482aa800f000c7278123000d01c600780031c9e01c42f585e91e263c541f780df02463bd405380031c9e0c34a568ebf026e4d3c7814137801e16fc0c3810f29fe0bdc31e41239e2a003c2df86f10dd20ca43a68765055501c60018e4f296e3c64038812303ba39b409b87e911363c64736862b1e2a003c2df86130c2a181440585170e861d343a48ef52d563c6a038c123001e16fc0018e4f0bea536c789807101be485a091c0030246393a042c6f10dfa013402884fc8043012c986400f801e000c72786150c2e021429a832f0712151474480211d4e058410785b9038606fc1ee8e2b1cda3c44044810102f61fb43f787e30f9a538ca9c8f151e260fd6202852a841f003c2db80848043000c72780a707ea3c540aa800f010a0e242a28e89065e14d42db802127d23c4426e8ab32716178c04180871e2652c47034021841e483c1ef83f51e2a003c04283890a8a3a2430a86171e26178c01085b907ba102a1fac00f010a000c72781650b6e14ac202832f28962b2a1c4cf1707123a9c2ef80031c9e021437e86970aa20cbc01e86190c2e24bc8c6438980060e24727432f810a1a5c37e832f1e2e154409395511d4d049e0018e4f0342067c7818e0711d60d94093432f841e021400780031c9e1bc437485451d120cbca6d83f51d4e061c78194f50ec90fd6a6d86f126065002197c00f010a1514744832f041e1bc430986150dd20094a588e07030a06447538f0306fa483c3b185b9275a19a2197c00f065e071475343bb86ca46a21c4c0850d2e0422197c0850006393c34b86fd0d120cbc78b855108aa067c08294211c0d0cbe7898085001e000c72785451d12061c0c28f031c0e512c1978f15288252dca6d936b1e225194736934f004a0c441f181471dea02d4a568ee3244a48c2197c20f0006393c37886e90a060fbc3b2926d061600848c78e6c8043055408082f7004248e4a3442f78c2a185c26b84dd2a523c42107c32f1d4e083c6e080031c9e512c2f282f6841f0cbc7538085001e0e2478885b709f2)) (q (ReplayFast.packedGroup 6 0x1934001810f287a0fcc056800701ae00cc001861328ba0614a05943d0c26185ca2283b500fa10b40e5832f00925194a5b8e50865f018c10dc8810921072e72993951d1902b600386f10dd21d9c0cb945c810f001c3268003021e50f41f98613293a086ca4780871df602b4a058f1e815b09a4003819701ae00cc001804927561f0401987b30faa184c30c8617288a0ed403f842d015202b4004828d023e08d47df4087800e000c087943d293a086ca4781972922035c01986f10dd21d9c32683f300821bf430a85e31df21d3c1348087026e3c7402493ab0f661f043ea81cb0a0a1124a228e2f00d601fc47e824d09fa51ac6c441cba73e072c7384137826e000a043c007032e000c087943d01ae534404381371e39021e04380330c26185c9d587c1014e02a210dc00701ae00cc3268003021e50f43098617288a0ed4a05807d085a4e54a688087030a02a43e0821b27563c7c2f18f1c8437086c13494ce821f000c197810e877737e41868dfe821f000c30986170d12043c34b845a843709a41318ef9061a3b0a087c00700061bfc30986190dd20eec08780df01ba18247958f291dce022c6c280b51d863c1c0d0821b0816394c18e84c505f6295a205c3bb29d24d046278f2b0d2e1bf4309861504421544a05946b0c3d043e00380030776516430986150f760fcc087840b085a5114a05806b09a6123479e8f411e623c9472f84c5154e193c2e183bf0712122c74b887d0fae4ee2327c4c5112a537c07b80fb1d2d187e56d8aa70ac22b0a2e0caa52c022b52246c7bb091a134e001810f288a01e4035861328161eec1dd80070082509426985c10ba33a440c18e588b8306240cd8e3a89a70c2ca6286fd07e6516437886130c2a0e24aa784fd28ca4d042e0826b09a615ec6c18d8b13c6193c32595488b830c2ca42819b0ca10c2e79a819b1cad09ae37886e91a761d8469f410f8f7e4e543df812f04d6001c185810f05a31f0c0c481871e19043e135830d00060eec3dd83f3000e516430a8619021e3a5c7478e7d28ba055401b82630676093c73f80472451043e135830d00060eec3dd800728b2043c19c945c83cb0134168410f80060eec1f980070082186430b8f3d021e0554026810303ca00c40458e3684d7000c1dd87bb07e6001ca2c80410de2184c30a86190c2e1ba43b3864d0b821744a2e804d02063a5c018808b1c6e187c0f28d851dde09ac45545c1800e1eec2e0818909a5170637887bb0dd21d9c2e088388f873a440d08e868ba3527ca2e810f800e000c30a8e790ba2043c26b91568f7f555c00147bb8436000a3d3c71718b51e96ab782cc8f43037406b8dfc8f3b05540a38e728e5f01240238ed28ca3078c790464d82aa18f60a98efa83cb010c00380030c2a07943fb87fd0f8e4de423091cf0c561ee401b8ec32a723b02315c255049a492230fd21b29ad182606f94cc8bab1a3c34b80e303b211e22e8ce971e6239e4b0685c39e7a535479245c19d1e3a5c3a78e828b171a6430986890c3208e40dd82ba8a731854a57807317e5049e55d857b0ac22ac2053c42d0769001e0038003024e0cbc05345119d6a1bc430986190dd208d413a8e9f0ec60aaa26dc27d23811366188945285571d2c41c412780061bc430986150dd2565c093840305564aea093d5970382049a269d26d1e8202f479a41bb8c32185c025808b00621bf437f81bb036a0452050c0a11b8112f630986151bb60c3c8fe8f391e861d240398de0824f38dc9368e31017b1d2441c4007800e02f4001944507fe185423091cf0c2e184ca9581272b2e123637886e90ec25172093cf3108ca3c9205ec00700060cbc00180bd0d1e1a5c09b81268893184c30b84c5076a3cac21684512a7e382a1efc6f10c26185437485fb0cca0aae949876483c73cd426e8e74837f0d643be41b9895e134a093c47d1531048e3bd8ea2800f000c093800702460eec053d597014d048e73d8043017a1bc434786970c26185c3748df7006648ac0c980cf0322565c7578ea31d5a50f409b934f21b23aac23e8ea9076a54ac74f876708ca10b475a81570e9e078a003c1270006184c30b80070556565ca1e8137024606e4a2283b52a560f7c22481bf1c1206447824449885a06fc2248e0b03223c1a224c08901aa1194a7687d1110212320dfc6f10dd24d3c4c941b9800602f402086f10dfa1bfc37b86e9037212f40359444837302f4020804d1ac504de309940a824737d4067803300060aaca1e8e8d008602f4347869708fa3a2c2328123288a3a2c34b8003287a1a3c23e8e8d2b2e3a3c02086f10dfa1bfc37b86e900d612f409b81bf09ee3a5426c81b8826f17240df8e9482473a2ca1e8e8d2b2e3a3c1f786f10dfa184c30a8617076a54aca5b842d1d2e13f4730814b09ba341409b8d0681ff1bf437884fd1e42048c79a4007817a000c34786970c2a0eec00391cf22ae16ec23f4007824e0714003400fa6f245e446b400780060eec00386130c2e003cacb94a5089203fc216840b000503fe37e86f109ee1bfc37496570d2e1a3c05e847d09b63c7478f80ff22b64b4226dc4db1e523cac26c85371a01136e06a95390fa2220496895030b863cd2224c6fd0de213dc34b868f017a11f47478e8b1d1a3a4426c85c30bfa340a21ac003082f184c30b94a4801f3a5479183bb1e5e0f8c06a86ff0dd2) (q (ReplayFast.packedGroup 6 0x18643098d851c4200ec34786970906032ca78803b000e186404186131b0a034471080a7019601342308e2d000202b471b861d00be033437f86e91c6204840b18e2304da4fd40408e2702b2120470c416380020e1c30e83c310ca200442d94d9074e0bb4263918f1c31048600386190106184c6c280d11c42029c2308e2d000202b471b861d0c2a126409093f506f6388c71483c30c66219464c880129b20d44abf412181a2001c7188001010602b471b86190c263614710861d0de21ba43b38e2701421d3c0f08ad2819711840688e2d0002020c0568e370c3a1bc437e86131c36032c20284991c6213f426e8d7903c22ad2065c0d11c36000404180ad1c6e18743098615019638c4a3084dd1afa18cc6278e228197034470d80010c3a020c02e80cd0c2618546278e23078618cc4348a05102647fc9c78e26814f000404180ad01a2001c71b86190c263614710861d019a01440ad83f9021e11c471a80cb0ba6029a065c0d10106001c00080ad1c6e18643098d851c4218741fc91491c62000406584c7296e3862065c6131aad029e01d81dd0de21a3c37e86131c3613ec8ff8e27189e388c1908c3503b657549c84007800e021e23a810e800f1a2404180872a461ba4ab9878b0002012ca1186fd0d2e073c2a5838902de00ec04591e301ee313c05686190c263614068805b0de2185428080cb08c2001c05381211c72397471f8e411ca2187431984e11af9029e0538e748243016c02f80010c2613240cd81210fa61f64431885d02c6351c6ac85650751058e000839726c60f0c8a240079cf23b240038e5f1e1e509479284e105f6353a065c08b019a032a09bc001072e4d8c3199144810f022c06680870195043e30a86172ab5021e0438083015a043c0e98e78821f021c08781d31cc1043e30c80830c263614056808b010e11dc23a810f0dfe1ba437886fd2cae313c0e980010c2618547328a1929621874a3d8d9e821f074c73b40ad880e2fda043c0830116012c01d91e301ee52c40568c4f00b6017c06680010196118423b8475021e3b6c769838709c2021c09a410f8dfa1bfc098811501ee020c02d80cd021e51a4099820f0642006413c8eff09c23bda087c08300be1f943ef88550fee043c0c481371e46171c0f34137826200041c383c1078613841078f43080a2fda087c0011d2a543c74540ad819a029c06540a9ac6a04ca053c13100b6017c000846108ee11d41d88f21026a0e1c043c7e510aa0f02041c0dd01be3b2c3d08ee70116020ca588eea8107037476587a101be3b9c041804b0076022c8f180f700b6000405484c91c86508c740808708c211dc23a8eed1dca171c29b84e110a604d2043c0dd01be3b9c00080a909863ba420287a11d96012c05380cd010600ec04591e301ee021c77685ef095102a606e87a11d96012c55480a78336062472194231d01021e2e381e70fee1f7ca3484d709c2056c7724083809600ec04591e31b7e39a41c48e810306020c04393b90faa1fe40f340879cd20e2437f86e90de21bf40ea9657009600ec04591e31b7e045c0008397099236ac775844d0bea08549af40839cd207542e98eec800f3a5c71b81cf1e85000e309861904aa097c11b8ec68003000cacb80030c26185ca9580830002001c79e825d27ea3b5a003c003021e184c30b94a5000d01863098619292a361492440078002021c12e80a70106000c087943d000e02a476a85e300c102a6000825504990186030805d04aa184c30c8e411bf64924a16823505da0a34a994087814e0004030805d04aa020c001810f287a001c3098619293a397c315942d046a0bb4184828d1e1e066404395311c2d029e0008083061a4fd492440018106000c087943d07e6001c309861700023ca406f80a7015252940b183b51c1e4e542168e8f0816086c3e240a9800204dc78f80a7000e000c087943d1e52037c79e86130c2e531472b803527561fec1da84510152383a053c003021e50f4a1f80068003000c087943d000e0774a2180030c26185c0538003021e50f400380ad021e000ca1e83f3010604dc000832f000e05541948417086a0eec0f687b300c6484c440840b03963944aec8e8a839750f422481630922072a224ce531c7611942318e19039e39720f6c32f000e055419483bb00c622040f64417821e000ca1e83f3010604dc197800702aa184c30b803500c61edc44087fb015252940f6c003287a124470540a9800e065c0f64001865e001c0aa8329000650f402086130c2e51141da806b00fa1144a5383bb0f66018c909888109163c74705840b03963a340cb80a92a7e000471784dd11fa39c2205c1852a390eee01a803700660eec6f8432fa7ea1cba056c0cd0c12529c0459524810f000c20b810e8107000c08786130c2e021c04180ad294a385a056c003021e021c04186f10dd21d9c003864d287a0fcc3098617076a502c21684511c12383c7058dff00921d3c2f180df015a52dc6f88035065d02b670480491c1e1bc437e84fd1be613744ef9548810f1a6430986890c2a186412a808704ce09a4131825d1dbe3aec7668235054e435a043c2550c2a1864780825b049e3b72041c087000e1934001810f287a0fcc0568083000e035c01980030c26502c2058f248107001c0018197030a397c0418e968817012491440ad810e001c37886e90ece) (ReplayFast.packedGroup 6 0x46a4a5893411d5e154400c815926d6101409b934b17ee57f20acc0011d5a022c261815b1a8213747544019800e0094a588eaf019a46a49a08001055e52cc7518019032a3ab42618aac826f184c56a8da30aba14dc6dd85ef1d65028e00380830dfa1bfc30986191d5603540708e1f1d3a313c01094e91b0a4bfc08a93410146047e37f86e906ea0c5a051d437136e48d45d240998c26185430c8dcf2b324dd2010c03b0c32185c01040838106026406c80cf1c4a001c0e08e9c8133028c04c808b02b6020c067800700020e5c3098615015a047c62783811cc6387c7568eb526ea3aa426e8d7d20ba0734186922b156d047e05180ad0132022c0ad8083019e001c37886150dd21d9c627811f02c604dc7398e791cd628640ac41638de21ba43b38e9f0c2a3ab475a937502b31d3c6214137989e1bc405686e90ece022c0ad861528be310c615937309ba083c0e18e2c823f313c1bc89b681171bc437e808b09f9032e000861326b6131cb238e5f290a18746c040a38132032c04180d901b6001c7558e711dce313c76a83811df20c8477c8f290de21a24374837f0eca1e143a8874d25e6313204cc08301b2036c003811f1d563b9c1c086f10dd204dc1fd808301b6047c06c8ee7189e3b5473886131df20c845fb8f3101461d8c3a58098826f020c06d811f000e3aac06c8ee70702378c04180d901b63b9c627946b0147020c06d80d91dce313c76a8e7100020e5c34b868908b2185477c83211826028c533411f81960334202811f095104860e18500823f048404180d9019e3894043811f02d2101406586f10dfa11dc280852a8243047c0b480cb0106033c06680010de2184c34486150dd202b409b80871c3638dc1c08e27189e388c190812115be09cc710861d186a0dfc3b187850d7504860008613007e04844bd4137870205640568c4f143204dc0b18e371c5a18cc7114137989e1bfc309803f007a5b440e58137236a25b41bf94b483971bfcb68803d007e3b74a1c8f010642257a0acc0ad080a1bfc3098615189e0e040ac8163007e00f450196d112fa25bca1c8001072e18748a29431064239920b1c04b015a101437886fd0dd248443b193af0a0211dc9d641598002184c30a8e1b1c6e388c713832112fe30ec4be861d242209cc71041218c3a388208fc405010603640678007019a00041cb86130c2a387c74e804b010e02b46278e9b26ea047c8ff803f2696280a08fceb51cc61bc430a86e91d3e1d8c190874b1885032e04180d9019e036c0038001072e1a5c3448615023e032c0ac85fb02b617d42f78e631d3a3aa47578eb3015a313c270843726ea117466340cb80020e5c34b86890242116406541218de21bf42fd85ef1c3e021c28040cb8a36147400086130d121ba47558ee70bee49ac3c18f3101961d4208fc08301b6001c00083970de21a5c37e86130d12185430b86e9023e13f427d85af0ea2043c1eb8cd508b23aac79885ed0f064a94065411f810603640038001023e058c0ea81e10396398c2f985f9041e048473a41e1800218547568ee90be617e40568c4f041e3cd49b98437198d075600083970d2e1a2422e84950b0a17e42f5857f1d3a02b43a8926d0979072e2df80d9019e001c02d805f0002184c30a81cb1d3a3aa40568c4f070e13749ba83c5198e35f443183a1112614520e5c0010be617e41078121038238ca0b1c08302b3033c06d80071d5607047174121886e130c659411f8106036c003815b03ee3aaa053c5fb014d032e6728dda814f056c045c3f928c1020e0038df7010637bc06983791bf9020e00381c11bed001e02f800101ae03440418007294e37bc0568c4f1c2e37ec0438e09070e18cc0458df3023e37d408080a701960f1441494688197021c70484d709c2137470a8e0f0bde10149e140a7800e035c0458df300be529c0688def0106313c6fd80ad1c2e021c7048633014e00041c3804b019a1bfc30a86e91be2032c26e8e0f080a47fc9c28dff063637e417c83211741047e00080871c120e1c11081cf1be2385427080cbaa6a235a053c0010c26185401f8a030c3a37e2045c0d7000e03440e98dee800f020c06f80070c124bfc0258c4f1e0e3b5406580a703a6022a053c6190c26361476194231ca6531c14695748117037c0038083000218643098d851d86029c30e8f310c12012c01d808b23c6033437e86ff022a09ec01d86f10dfa185430b85d503b254a48d7816509f5032e06f80070c32020c3098d851d8618246278ed5009600ec04591e301ee4bfc02d87ff100a1f640658e7127760c841ba8ef881973c1c01d838903ca52a472982fb023d029e0418375000e037c0418609189e3b5497f8f070c32184c6c28ec300b6017437f86150dd23be418b82f517d65364400883f065a08fc5b340078106313c0688007019638c40538e2d0002020c0568e370c32184c6c28e210c3a1bc430a86e91c4618cc09087611b99048605687491c6d032e0688007014e38b40008083015a38dc30c86131b0a388430e803b019a185420280cb1c36313c7118633140a47fc71383211875032e20280cb0002034400380a71c5a0e1c04180ad1c6e18643098d851c42187401d80cd009a057c8ff80811c4e09b471186330242217c1d2842d094904860fe805f00ba204c40388af048a536419586528197034400380a70106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85400d82dd12e5006e10a89730ac212c43c987350e221dbc00d888d1072255407d8a090c161a8c974893680371cd43b788f925f64be42d185a1003626bc4ed96711425085610a883902f2264210ac7350e2200f401f925306720b6c18a834f06ca085410d8941128e253c14384b10ce65aea10dc7110d56078c4c842158ac215ec49641fd926e04744b941e18e6a07820f6c60f03cf0ce43b141e5896207e207dc03f008203ea0f1c35916b5078614291e883ab1c5432a41cf8e6a47a20e5c6b50076010420f858308b9070e0229286837750ac8ae41638c1648720acc2191f3d04de14a90ec8247408c7cb818b210d0486a0c853c823f4094b249088820b0d740bb947081f71c7496a40f79ec6406c0c2900881c7054c81f40d587ae1402065c3a122b902fe390931081570364149957f1012200c43087c1074a003405540138c3a004c1d240bd84e20ff49cb40a78f4a07aa051c3f70715028607383f908ea53741eb408385820b3202ed36b0c1e541202dc50b1545014e39c93a08033163cb138588802b001c00a8e63010600640298e1b00965444a74934100b639a40708e71089a29f473a405b8de2184c30a86e904f60e04a738de880a7005406a80d31ce202b473440198032001c00a8e630106014c73880d501c2386c73494e9268239e437886130c2a1ba41c087630d760282029c019000e0054731808300a611349b293410b1d014e00a8e75000e398c010c6890dd2016a00cc007002a398c04180cd0d2e1bf401080191cf2014c05385f30bf217ec045820f0a9639d4093826a80a7005404180071cc6006473c8001072e1bc434b86890dd239c406a8e1b2a2211542fb8e730ec202f2010c001072e1a5c34486e9268251f405d858508a9006600380151cc6028c73880d50382386a00ac6970dfa1a2437480150032014c01080a70be651f42fc85fb0a96083c02e80a3880e0f7a02ec6e90dfa1bc43b284fd28be34fc09380fe80b71e0c53e40218106006402d9585089a53a402e8021019a46a4347844f010f1a243748783013101761bc801480b7005402e81690032101402d934100a61bc437e8a7d0a6614ac4df8021010e048202ec05b2682014c00c801501061bc437f86130c321ba4045815b00ba29f479a8f2103c6028c6c280ad062e1d9c7a094790196528a051c0152682016c53e805d00a6006404180cd00421a2434c82b700761bfc37480a30632162a051d51102c208ac24980e280bb0064045815b00b600049a0801501060ab402e80991dd63cd479080d303c638cca88842d0146131c72c816106ca04ba051c0011a6e34d49d3859503863cfa04cc5ff2a9a366a02ec6fd0d2e554202dd34100320f94041405380320054041805b2682014c2fc83e480a70054041805b268200ec34c868906fa0e0415b830d0376014a02dc0190106561422680f301060064ac2844d29d200541c0805394fa008677580d31c65006600a80830032008402d803b0375008600c86ff0dd2186404186130042361418d8015007618541bf81bb1de626fc33285391c6e0354798402180320054041803b0376014a00cc0150106033437f86e90032008401291a928f24fac04180150032008408280cd004a46a49a086890d2e00041cb80b708aa1bc430986150c321ba46c2805300ba17dc3b2805f8cca263a02ec6f10dfa1bfc37485890386595a010c1610dfe184c30c86e9004204ac0298d8506fe0c5a00cc01501060064010805b8702014ea5c8e2501aa3b9a00cc30d002a020c0668699004a0df41c08674802b020c00386fd0dfe184c30c80190132005475580d501c2387c74e8c4f0042361497f8115023e50dc7519235136e2e7c1ad8a4e802b001c04c8e7b020200643bc808300b6017c02e80cd00021bf437f8015003e009408a80b7235252c42168eaf00a63a740698e1f010e3aa41c380bf0146101c50e84db1d3e26dc9dd883d10b2038c19883a3092a15b4af740a3800e00041cb934b014502fe01294b11d5e0abc09140a3800e020c37e8697004a52c42a88eaf0c26028c2bd85691a8d028e75787790c261702029c6fd0d2e0094a5885511d5e39ec00083970c2618646c280ad016a4d2c75181950b8100560038e7b0106184c30c80211c3e034c0448e9d1b0a02b474c8c4f026e00040038ea9070e3ad4029805d00723a6c9ba81fd002a1e7c435880d078602fc12140998106001c00083970c26185430c80991d56028c07d8021009e014470f80d31d3a3614056934b26ea2812051c00701323aac04186130c32041407b8e1f01a63a746c280a281ef0004003808301323aacab98eaf020a38f426486fd01ee03349c8842d0032016c3788697010e073c7548eb30a9614043ee84e10ad234d2051c0012ae63abc71e84c9072e184ca9180ad1d464d2c0d38aa48133001c0514019800e006404c8eab014703540e68e1e8133020c06680192a9e4d040038001072e1bfc30986e92ae63abc04c81051c7a13240ac8d59155a069c75182af269630fc18d942917ad0266003861501f60084035804f00a2285c70f937501a62fdc74e40198106001c00083970c261a2430c86e9014600640108e1f01a63a746c280ad269602649a09585089a1e0a04cc0ad013204de0ed810f88e2043a00cc0a3000e39ec04180cd00020e5c34b86fd0d321bfc3448025022a) (ReplayFast.packedGroup 6 0x15c518870f0f3e22f444580550f6a272202ac6a5086a28c43cf88bd111621dc38785bf006600e44e4857708761e9402a40598e7e587202bc55f1422188c3df86a50f3e22f443b843f116223e4445870f0b7e00cc01c846f08761e9402a89b9262a2594b6a892280ab015402b80592c12145c44c8867091d11be2aa8577137226ec28e873f235616a49f9846f0bf910fe01980390822159421f47bf8e1e1a943cf88bd111627143dac039006a15dc0dc4623886a28822afca11086a157c5108039006a1a8c387879f117a222c31189c50f621ed4281851d09a212b425791df13991ed6351870f0f3e22f444588b111f21efc45a887f0f6a12740fb86068f7f1ec401c80350aaa15fc3be81b912560d844e6931512cd1ed650889110f6a25643b48649108e26023ddc2dd06011ed61a0833f0c561b4c30346238d461e7c45888f9117a222c38786231332155401c80350372266c98a891f255a258a311c6a30f3e22f4445870f03ee26643d8862313391ec62b087b08c47247c2bd8039006a58240dc8503133616a4300455f9422157c21a8a310d461e7c45888f90b5e24ec2bd89c88abf284421a8a31132e0d6c49d4475861e28ca21ac033006e00e421a855f141e11d44d38585258245d4b438975069e255c8ae89970d4e22fc142881c88eb10d42af8a0f08ea27cc2c093332d0e25d44ab89c9233e24ea23ac55f141e00cc01b84751391157e39092a72d224a0c9a1858112ea269c4e4855f13e510d601b8039006a00fc31187bb0f6a10d4495894d13d24a9c8ce96910aaa0d3c4b389bb22fe262c38c882d2d2510d631187bb0f6a00fc3df84352d22281a21ac033006a25ac48b8965233a0d3c21a817712c11efe2af80330072252c49186ad06ba4d4c43889890a52462c14288e88abf104401980390abe1c643d88889110621d4294843f0d5a244cb0989448f6b558401b8035133a2684953919d2d2215541a789631332261c16f87b48f77188c01f8033006e1eec3df894d08ea252a3dfc7bb0c4600cc01b87bf125611d449147bf806e1efc4dd87ab06ae262a3dfc033006e11d44e247bbaac2268a311c03f2ac21c6c2c092a72666554c3c386a1069e188c3dd89a28c4700dc01a894312a6251438b82df1176188a3ddc93514521afc3b7860d006e1eec1429161102e2054458918b119e10343df862312e11efe4b589ab05be5864b1847bb92c226348cf89888f6b12c438c96332c5e0c0a311c03700721c5c31147b1896258ca3d3c887105a58cc37083028f4b00cc01c95e08f431c442b084b12c66222443a803300721aa4b0d479f806e00e438786228037006cb2a438d80360e323c5c01b2cb91d3e00d95bc8e9b006c978474780365982323c01b0c8d1c7e00d918c8da7006c8d246bb8036479a355c01b2ac91a1600d94f68cab006c8cc465380365092327c01b285d008e00d80228c9b006c9b744bb803612ea315c01b2529189600d91fa8c13006c66044238036108a2ffc01b23c5175600d88e68b8f006c8d945c1803646ba018c01b0061020600d808089bb1b1c26e455b847e156a14ac29505223d222d7c70f2301162e28e873f266e4fcc0e481bd2d2e23922adc6c123ca18422a8c1f124d1152625f84b907b9150e3b892c28107034c041401384c6004a082c7170209078e35581e284570a14115424585be091229bd5ef1aa114561878d648a1f0d54b7244e38e66150a26ec7332b19136e38993c489ab155c3da44d38d4e1e9a266d4cb00010eee2b783ba898b1be402e42fd8e260bf20dfc6ab037d12362da8de689171b1c6e344818836516a23bc715265d11d6352871e88e3159ca7e440b8e32102a1f9c35107e5119635295c884d70fec13543178c1e0c5a18ec60f06390c66307831888c7183c312445b8eda4ba2224c7312d0510d62b387f0882f1c5c7e2440b85be4f8a1fbc71926b10fce38b947087cb1dc43a343df8e1a4f4a1e2c5632c2d0f0e672800087830994918400d828a03e4270800d29190eee38c936687631e5c3c2871b10710ea638d878a874f0e9c2ad855713950e9e4de856d13e90e962b583a122810b3e12c82ce8747014402684b92ad50c6e307831a8717006c8cd40c380365462006c7cd10aa030c00683c0870f006c37987612abe09f4966438182a6174c0f5405d82ca0172198c25b06420cc4a8a813886ff00a4016818081cf039c9d1437d8296052489342f580361bd438081ff2d5e00c2161c4d50da61332136c01b009a48f2135c4f3281e00b41ec424d807210cc1f492aa848b1c4c1aa96b28437106c10d4211a79a086448141fd832e060c7bd41cb850e0b0a05fc11d0ade143c82d401b803628aa01dc7710d09006e00d8a2300761dbc49b895506d65a1c01f883912e61ca427189c7132216043a389ec807702fc50489c7007624dc38a89a52796072c4b981fd13da04144c840418ac6490a01dc93712b60a0c05f899114120d5c052803b008208ac4b983670422271a115c35704321ec49e6421b8d72116210ac71b0f0903ee2a48180807f1c6c9a1401b8036271a01ec57d2d75006e4c1830f12b61b1c00d8735007a00fc07d88f31202462c3c8809f05c64cac9278973069e499207dc215069e24dc388857b26aa1df44aa86a301f6282210ac03d007e24dc2bd935512aa03ec50486a3255a49944b9401b93da)) (q (ReplayFast.packedGroup 6 0x1c6c938879a852b0a547f282931e9908361ab820c8fc31f8489b85d321951f862e785e721a11f762c984b702411f6eb6b93490585080e101862e8e131a9462f870919b11f6635391948e134f34425882d110e2a2465e835105be1c6c2b7811d08165b5c1dd8329041608646648cdf0e7e1abc384479b8b0e1e1a384c7650c5e140c1cb82c28d4b00fc593446f916a20ac8a7840b0c9211ba0ddc2df25024f34324884d10961da4922882d065206ea2d3c60b0ee62bcc5808a3b164a2c7c59182df0e2e1ce425891910e110a3e3d687f5051d156638b82df0d4a453c1d088b527b2462c3418344896b215c26844b382ee16aa20cc02d005e0baa170c3e123a5005e00b950903010a665228a3f149228dc2ab8a34851f02943568558841b0a14356803a813b1afc398860d0ee60b7c9e68719023a2134425884f23ee231c41688e10fea243499f8303041a12cc25a84af0abe0a642e9859d05c206c404e8419051d0a6635f860d0ef2365c3cd927b121e335c45482990b4d1f5e30e83ed0cad1f5660582dd17651f4e32484d28fa305dc2a1903c8f9b584c8fc834c88031c6420047cb85ce08d23e4c5b10c011f1639f851d00ae1d92360c2070d3d0c1639d823f077e0c143604429850e0d2200dc42900351f0e1ae8b1a8f8308d419a93608f7f1b0cb3547bb83463e3a2e4c4b108220e8498f93db0f6a22f42e4887708711ed61d0927d263d119610c846522e62a3a3d8c58126651e9e052811d0af23daa31cd20509c218e2179c07d25b10bc613b827d06350bbe17882ef05e64132178d02f05e243e23cfc2df02c51d1635f8b9288070a24aac438f88060e3c1d946db84f209d415a46938aba564a246c48d22cd19f6a8f8433276905ee080817a8b570ec42cb92b881830ec42cb966c81531accabe400b84b24ec43e580c10012002c0544565884a45ac2da95730e89155e39a83b10f5a165c3b78557096214ec33d867f0f22576c48243b18b2e242c3ca85ab0f221b1c5cb890b0b2e0ec43cb88390e361e1c1a795530d6a1adc953881b266619f45d88a790aca317a33ec90b0b2e16ac1d893330f2e20e438d8787069e554c35b87910cfa213c29a879f0692157434945ab8f2e1e5441c83b1109e1b6c39a8c490e361e1c2d58c068bc71cf432c871d0ec516ae1a785e3068d0d3617181770699145e0bb851687630ec42d58c708acb2c5c64a821922c219f42b247a597b62da4399935c8f432ec458b9305192916ae28985bf0b5614d43d0803f28aa07a23d0c5970aaa16ac289803f0b7e213c29a851702ee5154349479f909e14d41a783670a2e05dc349d1c5279a298228bc90b109e0d1c37085168b570ec43ca8d6487630ec426ac90b09aa165c2d5462b86ce2ec226ac4d5109e14d40bb862b0d260b7c36ac36714c11a4e1a78345050a0da48e2462b8b7e16222f1c34f02ee493c52544d58b2e13542f146238e6a31122f1c90b0b572dcc36385658f221cd460343b18a6a16fc2c485bf23060ec22afc6bf2dc513562cb855523ba220c258890b109e16fc28b834f0abe19f435f834d0daa0b6c16f879527821e5c258855509aa20e42b28bfa89ab1e5c2588597233a0ec441c86b50aca2fb426a8bbc8acb4c24b1591708abf155425885971216213c28b834f0b7e14d43c886db069a0a142c4919d0b2e0ec435b86b516aa1354593451782420d2436d96ea89a3220c4158719023a102c9e784ce8147028c8e583b709ed123eb1095ea887f11e42038692886b07cc0f78080860302e405d8025268909b61dd871904d90a7e019803528ed07d601f803700720a7c4c3891d12c2251438c81f522fd0a7e01f8033006e00e401a84350e320b7c0fa8303102e20c444582c30602247c48986ad050a0a7a180c8730fe600cc01c8035036210fc4a88301129110fe01a80330fe606c401b803922fe17944cf4435806600dc01c803512c6245c4a1896922fe0a1444391610586206c3fa887703620c062f1843a84db12bcb1241f5806e00d43d341f183e207d40404055942210d402a8a2080af07dc2d993df09a2181202aca29087e015c50880550602281c2478591135a09b4398860d0eda27ac4c089d9013e27141718711095e215c0fb888325961ed44d144d189320e2a21fc05700aa0c04503848f0b2226b413685a113b109b638e851d0e7e1d843b286610cc60d041368051087e1702136c51d2af24f7c136448f860226b402b8a1100aa281c38e86bf0e62271424787110072000401a89a30f4215dc4f587770b56562c44387b505862764281873f262a0164083952120a9123e3888a110d7e1cc4358848f13d61ec444189010f21123e24a93e72d46455c2d592cb27ee06d4209443f8c564a62180c05700aa2844180843f0b2216942d189d30b1627a221fc48f12f21afc3988791120e270c3988711087e1afc3988037006a20b446286350c921da419483390f7625aa247c9790e6218341dc83bf13a6147498a805912d627a438982dd0b46270c3b684b1253e455221fc039006a140c28e89d3095e475444284d08603284402b8301087e260223ac50308df0ca43b4443f8ab62562180c9d90e3a147439f93150eca1d8419486490d7e1cc43b6860d006e00d44c089710e260b74180882f1056231c42b8635095a0ee4b394057942210d423a8a3080ab284421a855f0d4a) (ReplayFast.packedGroup 6 0x3a1429f829f290206bc0a6821301c2119c50592408197030417d8771040a06ec38d87850d42032c16f93cd0456084442587270e7e058c25b8abc81970bec065820503760f4c53940cb85f6081406081bb233e29ea060c2fb0376081406080cb07e729e41e9d19f18e1032e17d80c1233a3252060c205279a213c3d6884d050a0b7c0dd871b0f0a1a8434586870f0e15548ce92710182032c1e28d572c2622e449885a30b422a5c3e28ab4878b4f344269245043208ac98f8aa8819749142088d510e3212c445c92430892168406585911ae234746db933d07a610fa060d3cd109e1eb416f80c1241a4b9c6ab873f04210bee38d87870aaa08140dd841105f60edc1e283f3080f00fc52343f382ee0d4cad88516878b08140dd8159233a1c6c938803f0b2216841e28b5516062c1451b83a10e7e028c0bb835321310f162d085a30b221c6c93887870e6a161c10282df007e46745aa871703761c6c3c286a10d0e1e1c2aa83f30e7e0f121f9cb332bf229021e2c2df16aa1c5c30584110ee20f1428e87ff166612d452043c583ee2d543b287610c0a0cfc3248407090a19a49ec96390742015c59643b7807e2c5a17dc03f163606ec01f8b3b161a2bc414387cd149108161028071052f00fc57c420580e22f840dd8071007e2f4c5d8828514c207a4b1141bb840a01c438d919d24e200fc14b8a5314762a140dd8a6e852f01c438d9271177a1dd438d919d0f0a1a24038820507e600fc17d829702b21e1c2aa9271076e2d5458f84b108ca2c3c1a983c509a1119639e85a7161d0fce0839437025e1cf4af943b786ba0edc65c811d201205dc62e43b786ba0864b47908f27fa060c9b290a885f708ec9ea833f0ed10a5e10280710e364674938803f176e333c4148b22840b056438d927119a201c438d92710f0e00fc102829705f614742f4936b151205dc5878ba918aa315c1ae811d0b42413217dc0710e3649c43848bbc852f1c6c9388c6302ee2a3a102c0710e364674938803f040a2efc6718b2b18c6359c547811d07e50816038871b0f0e155493882050e122ee42d584b117690816038871b0f0e49c401f85f70a3a17a4293812f15122ef410285a1211642740cc9010840b2c84659835d023a40220acc0710e361e1c2aa919d24e200fc0b795af052e140c1db950b02b208142fb8bbd05f62bd45ef8bcd14b20e840528f931f650bee5e98bed0e2a45f4ae6420582b201c45f3820502b205bc038871b0f0e155493882fb0b2e0ec42d587ad0962202217dc15900e22ff2102c15900e22f820acc71b0f0e49c42c38465102e1c6c3c2868705f61e1c14b950b233a49c41db8503007e56bc0b780710d421a2c2aa85f70bea14740ac820509961e6cae6811d0fe65ba23cdc5911ace168c2d0879b19e9132e5aa835d014a3d8c08e8d390b42356a102c2050e32573425888a1110e132c1d08ad70b422ad2102caaf0b422a7a0acc15915422ac45608a430e3212bc10c87b482b305643f88b5482b30d74052820502b1119640b871b0f0a1a1c17d8787052e542c01f92710d16467438485f50a3a119465a8a81199e45cc591446582de206c6618ce308ca2caa40dc5910b461684654879b839a11fa17dc71b0f0e0a5ca858503007e49c4ad7919d102e1e6c2fb85e905f62a245628ad1225a2aa240bc071233a00fcace8238902b0b7c108c351042120360888703257e0602405cb471b424a04643480580e21c6c938803f0e122bca14bc1d1052d05665e68aa11a8e056465a47f195ea2c8c59a87f1074258423ffc4b709622cca17dc8030ff23e8417d8f6c8ff3068c0ce9026852f1c6c3c28297076a20343c3927100ae161a237c49b093202021dac68b0d0e012c0288482852f1c6c8ce8071007e203419f823b24e256bc40a83b506ea291c09bd111026e0a4414b8fac826f04dc7d043b5876a205438d9271007e4674038880d067e08ec3c391b10aaa0ddc23747f18ff22cd41d087f088df56bc401816f03d22dc43ff87350f22241444f880b100a2c4cac8846e8fff2e7c4028afe876b205438d8071101a46c48ce9271007e359c64f864106fe0ed43ff48158e3649c401f95af0f0a4674038880d067e08ec8d8832902de1a8440a88171ace327c3208daf078a20ac2058bfc902f206c40b86c517c220745aa8b2316262c1c575860b081a0b8c1a982872901207640e8ccf105306ec62c481d9f3e08646d0481b8b462f1c237c81b16aa2c745888b2d08de0d4c1e2481b9a4208640dd8f9f18a5205e6558d13178a0564597481580e2467438d9271007e205c40a8a5914862b040dd8a74902b168c40a4817952e295451e81bb14e120566b38a631492119456b48138b42168c54941bb86a206ea408c5e70bca452a406c1d10e361e1c3b4880d080e49c49ee8586901b46743b4871b0eca1cf492a81b70705202e404932117c12026abb853f179901c619c871b0f0a1a248ce8787007e1dd4403880b0632202498487692db609dc334802b00e1202e37a82e72db64962404c80729b601740b2802b0e7e08d43e0807f0bee14aa403c339278e0c5402e9302900b0d74401cfb9209a065c86847ffa2624134263913a8ff32c8c1ae8bb68fe70e8445188a110ea221cb0d81a308ed1fc608e8f65033a40723f7cb5517da0d7456847ed852e1fa630e8b5485b301e403f82d88f37))) (q (q (ReplayFast.packedGroup 6 0x1f4442588831b5e0d2c1dd816f1b8a16b42c0854e876f00fc038834f013a03041b392eb074a12bc38c83b7078218340e783c5850a0a1c57643c1895e2b645ab93c1114a0a146d281cf0b02182c9538dca876f1cec38c84af0ce61dcc38d873d0bc6496432483b7148e2d54452860b1016215c93d88b5229e2c9a1dbc4af0e36560440a918b15a222942688da10af249ec66f43a58e362cdc6b382852b0221348fb918b118e24341d28d5d0e7a178c3ec8d56874b34f439d86bf0abe18e411f8b7e8733560459f42ff82ee0d2c8fc88d085f7168445c429f91160eea0dcc02703710a661c9841907b10a5e84585e721410a3e2e785d32109084e1f084fe840b06240c1905e84070b7c1718ba683eb01fc25541b18e6a1cc43998c2682c707bc0b640e581ca0202090c1212186178486041218bce179489140cb81963d9c06f8f588197036c06b9020813b1cfc038871b04060272051c2e30e6a20dc972409d80e20dbc04e8d670e7e4964324929d02c6028c216809d00e20d9c1a7803f0e36354459b8bd315524a0416f85731aae048430986af0195028e04e8aa9013a028c0d88cbc8373009417541219a922dfc5dd95a1024106c60d8809d02c60b7c35a95530aaa1c6c93d956100e20d3c6a4817716fe2eec090c48b024106c604e8d6682c7027463840a3813a01c41b38bd2813b058c04e807106ce2ef404e81b902c6028c39f807106ce00fc38d86ad0ad608148b781f50742084c530862b014a06c421d935317c2459c2da95af0b9e3f020d8c871231606c2109c5bf09420e84000877514c218ac5e380a50ee60a14244928b1f7a0e9435e80b90f02023a0fac09d00e20d9c5f6409d840a084c0dc816301461cfc038834f0e360c9414781af013a33448cf8da0813b01c41a781b902c6084c16f80a30e360814147873f007e027466f87d923165a9c94b409d8e3601c41a7873f042606e40b183250146081414781af050a16fc1b381f50ee61d0c8cf85b71bae0a5c246809d27810a5e35685bf094234842ce848923121b142068f2d22d90a3e19282df050a1c6439f8a8915a21ab410c87d9263e17248c588bd158a0d2c43b816f0596459c54c421394f20814051821302c6317a109d19f192908160dc85bf02c61cfc0388367007e1c6c10941b982c61cfc0388367007e1c6c0dc8205175e2c54109c6130d5e4a9c31480cb0b0d06e639f80710e36080c0b180a30e7e01c41b3834f007e1c6c5f38acb19b2467c2bc8db9035e184c3578629019636620b1c73f00e20d9c1a7871b2ac249ec35a95530aaa058c0dc8d9917ce06bc64741b982c6558456541638e3649ec0b181b9158a2b8c2ab8a688423013c13880808373058c36a807082c7058c38d807106ce1ad4aa9855524f62f845d884b102ee16ac5fe41638d6a554c0b181b904221c6c93d80a304260ca42058c311056462cb5342138e3649ec16f811d0d6a554c2aa80a30e7e01c41a792590eca192428184d31b4230c4b53884b110e20b43ed42118e3649ec64341b98aaa028c39f8071069e1c6c0d7859704220ca40dc82dd180d06e638d81af0962047438c81b905fe192441584170a5214ec33f87a30e6a1cc41cc8c04842301c42aa811d0e361cfc25887190eca140c267888b09a9058e0b18c9e8373047438c871b24b21d84194850329820fda0b1c6b52aa6155438d927b0e7e01c41a781af1b5d028e39f8071069e00fc38d80a3080e0edc0dc8205007e2d3c39f81630e3645bc20380a30d4a15e408e803f16aa0edc03883670eea1c6c1d08001020e0d3c1b7837324b2407432485e70ab1081639f80710e36080e28e81bb86de1d920dcd27b0d6a554c2aa81b882c700fc58b871b02c649ecab092a70aaa01c41b380a3007e06ec14c8a4283771cfc1a781b9968e06be16f84b102ee515c26840cb8196587a0b1c6af0e7e18a4953861300e20d9c01f871b0196587c2c3851d01821d92065c41927fe0ebc10140c186de01c2051c07106ce0a5a038c03f00e2028c57c803f0146291c06080a3007e2cda060c03f0146032c06082dd1611032e051803f0ede1dcc58d40c1835e047438d8787018216040518805007e46745aa83a10e2e182c2aa8163167e1ccc0654163835e047438d8787018216040518805007e46745aa83a10e2e182c03887850d121554938877516360d4c0b1872701962d120d7c11d0e361e1c06085810146201401f919d16aa0e8403887850d1249c43ba873f22de041c8228353162d058e8b781072089028e060816301461c6c3c3858124e21c241e283f281471c6c0389271177a058c38d87870182160403887850d421a2c343919d24e200fc5d881af14c22f4c0f480a507421eac5fc81b90b22166c2ce8bdb178e478439f80a30aca3eca0dcc2850c164c045e381b90abe1e9424693c0837324148b181b1ad4e2e8a0d7cbe71596467c6a841638e361e1c0388555233a49c401f8bed192a1fbc66f8ad11aae0a149e680a5023a2134425884f103220b43fa95e30816482c0d8415982a60f02060c0c1233a36840ac8205018206ec0b1822b190d058e0608ac482b3030401f8b46819712bcb1281b88183467406080cb192e032c06082fb0376104410281590e361e1435087870aaa467416f8351050a4f34426884f10ea20643d687f515ae02940bb8dd322c211c414795e3087a) (ReplayFast.packedGroup 6 0x1fbc102908b031e409a102c205033640423f7d0a320be060c8724653aaea19ca0d2c6531d69047e08f87ef103a3ddc0d29000903b064c0c78f58845b08b4054423b8f6a08ea40dc339070502be05780b30d560db2147c177051d205e86382f920512056648835317d120464058cfd0ac63462405ca911536158454a461ba722076a2d3c61b21ce169c814452f834a14ba3e8c2f1067608bc13f4141a1aa1f42067c141019d14be7c78f471ee214bc7c547d1a17a42dc7ee9017001a41a23cdc79b030a060c7b0462b8c56402c3e890848c5718ac3e881851ecd18ae315902090131aac18e447d800248a423e83e11e39069e0d381a1031e420a402c127153d1ffe35c82a50d3d07f60fe925a8fe710243b147f1a48e387a3f7c8dd023e06240cf8f56828303740a0443f8d720a2415c443b887e10ea3d1d1170f46034c7f847eda9421894ae246af8daa1abc86747a38f46445a3f4c1870306413a298c06b00ce14c23edc37b137d1f6613288d2852f1014255411f852e047a3e9d4871ca51f3632f80808e131c2407b41a1833606840c49008860f0c1c95e4709a59e4efa095c12b238e00948d487c4833b1f343848f5f033a40d23e6d0b51f1a068c80b47a3a0f244948828ff10f0705242974709832e06647d346d58daa1c247db8185213506a60ca81a91eed1b560c381a10da9186e30d9061032e3f1a2d5c5ab0f9a067c0cd8f5e88cf1e0c233476b8ed61f4c80941fd8f4607f40c28f5e8fa7065c7c447d18306065c7c045c98b923f3a3e6cfab032e40da3e5c6890d2e11523e2c6890d2e11723dac3190f960c52271c6ff0dfa138a3d2c18d2111040e08195fe8a5f0c840054419808a1062269c07900ea14ba198c5470b110806269820121d2098c886429791ba403c0c28f6a81ef0cc407b82972cc640023d1c1fd20091e6e7be8197200d1e0eae78fbb032e413a3b8c35306c230223b5c183030a3dba38bd22b1bee49e46f881831be91c260cf81891efd1b560ce8f848d5f3e640c890888d4b3dd40cb8ffe8cff296c566835514ed0416a2081048b5742ec2d5901688af115c05b467d8cfa19fc0cc81a120c119fe89f819b209d19f68699029034e439a339c67f0ce619f47ac81a9204919fe33f819d033206847b5467fabbe066c0cf8f628cfb069c9c08f988ce73e449c0901a88cf434c81481a31f39112622484668cdb40a47ce818b21190ac61fd83da85470a8c158462b83163e5230dc19b033e3dba2e4c19703363d4a2d5c1a51f19169e0d28f9c8acb1a2cb1b45438092011c0218fe8806700d401c80331ec9132ea93939d0995034606885428833012420c455987c60fa483b446788ce3fdc0a490188aaf095412883d289a7080426940d181ba03422a1c0d101c203647ca453f806a00dc0198f5a8a2f4d2c9258b548a17000415a8dfd1dc23bbc3f68eb889ff13541eb44e3822a17fa26ac61724a111c60228470896b19b433282772cbd11f601c80df08f910fe06e843e887710ec21f4449829a112221dc0e108750806133825f04ca131c87a4113aa4e00bc100811281af12d406b44d3898e0982265c6190e05131e12a940507a512d61f483f122290986130826921dd11f61f4922885230a445aa4471808e010c7e8446b8ba62042071c15101c5119e0a7814d028a41aa072c04b01c9035e88c83ed2225034606880d701be3ea2068cf8d01b642e2067c0d11fba033c7c6422384460c6a232c3211eb911260a981471ff110fe9bd93771fd509e613982790635034606b80d11e9506c60d887908877034c7ef441980863f52149c2930fd1050606980d91e8d042e0858140882f1acc206c71d22f5102e3ca876a880f1a2434b845887e70f64884825f21e10f66130826521d50f4e1e983d904ce096488043d987a643f412e910c87a7096c134826521fd0f061309536874b142c6a8433181ee067446d4297831a06447ac40f7a4ae03da005c2c100150036235800c851f0a3c14b401182920cc2004d233098e0024008867c873304f40b1429f83025b6401842198a3a47aa0a8c15102aa055c80c41058d2e1a3c23e40c182d214aa03dc07b2d69027616f811d29825b5a038c17709c500fe10c8c21043201c41b38ba3043200fc584871b020a0e941e0871907320b7c3b9821901820274038834f050a312c6148c3d0e6612bc17f92a70bc630c462085810c1a30dc14f886e826758a409943c18aaa15e43c192a70d6a337a1d2c21914d1041610c8a690732086401f871b023a186c5849297020a49ec6184399980e0866060809d00e20d9c1a7803f0e364bac1cc8c9f14f231c43158c7f162e1dbc39a811d0e3212bc1d28c990c1a215c41588832dae082c10c8c950d5e4a9c31785552c090e9639e85e324b21f4c64a439980e20d9c97580c1013a0d3c01f877307322f4c5fe8af917b61b541429581095e229442591f717c224341d28bf30bc64cd45f683b78c16073a1d2c4af25f2157c38a859b232616045f3439980e20d9c97580c1013a0d3c01f871b074a0edc59f8ab91b220e6408e8735109647dc443882d121a5b5c10582191afe1abc95385e30c5e15546c383970c1a157c16185430b9635cc2c08d7a876f00fc038834f013a03041b392eb074a0edc5718b6110da0a141e08ddf0e7a178c92c87d31bad0f0639d84af0e321dcc30692f910ae)) (q (ReplayFast.packedGroup 6 0x364c6a185c58a1a14146b544ef8b8a1a721bec4ef0ad90cf63f7837d20dd085e19e82168adb15b42e585d321c1098e13187d68b8b176c2ef85d721b513be2e284ee8adb45342f290e489df175c2ef90e289db23043d683b088ab2d543cf8afa887f36742b48ace815f02bc648443790721e5c5714223866a088a109c21315cd10ae0bc806d1acd0fde2ae8575035d0246a7480b92b0a024423f439f873e20e2102cb432a9e0812111c2e704450f2e81c81971f590f06352906e873f29e49e88a68873b17247f141a79f4a40cc0cb90b281bb480406e81a6815f02bc6e442e185c2409c7cd818b21150d162e9871a867733b42448d2e85c30b8480881851ed90b860cb81831f0d084e5578a7b00da29b20efc001086e10c470541af9b625a546da40ef80020fb41f08f24815f05e461c4003807e02bc0018521288a1a5c3448751042647448b583c12a1611540778365015e1f6c0ef81ae81df1bfc374873f06da0ce40774213800616dc057858f00060e8c30c86170f1503be18d80ef0ec5000e29080af288a184c1a78503000635446e18db9191e366438886a3096215843be88f9110e133c6a88dc31b3215843098db900020e8466c858915961f2c3e2811d02ee2f9c74883652b7d000e109828d015e0d943ed858901324dac7758e5900060b8479f833b0ea10b86000803909de13b400a8e7528ca3c840a282e0842702bc3ed80af000200e43a187510b1202641b68eeb05da0ce477e826506763cfc27784ed002a39d4a328f210292084a19dc79516950c96025805108f50c0e9b48ae2859705dc24740af86e202ba161d3251209085e19d8080840f45949ae41ab905a5b5a057c1ab015e081c0ef8365042d077e281936b266200fc1b6828d069e0dcc0ef803f0b1e4cb43ca8acb13f627f45f38cd905be0474b6a86a9085640dc81288f902a6099406e888723a60e7416141ab815e081c01f873f069e32740d7860f06720d943b18b5f0c9206aa0d7c03f1aca370c1928ae119d6163c290850326d62fec08e82cb204a559c0d7905722d62fd2165cdc30ba6179c82f90570b761282103c03f0b1e0d3c6aa8deb1ace33b457187110d521df447d88f310ea14a41038daf2c26327a103cae319da359c6e2873f0eee45ac02e84a11a5e462493a82cb09122d841cb8dd720ae4b5c436411985ba0fda057c119015e0d941038217a65a4cc438881df0f2a2d3c0f18c36840f00fc057836516be327439f83390c1e1d8c3248119069e06ae01f8dc318922e5c39a9581109a47dc463890d108e4d744248b4b0b3a123469640af823206ac998811903564c6408c81ab015e077e2b696bc815f0dbc08c81ab265a1cfc3ca80af0ec61c746dc86a3048a2e3a057c503069e04640d5932d0f2a2b2c08e81df1b3212e43bb871105be4c9446185230a421d6409d8649083e1ddc01f836d0d724fb42db91a102fa072461b8b8f2a0e0bac423843f040e4f048db80ae83bf1c44b6784b1240d06ae01f8dc306e606aa0d7cdc31aca2b842b7811d0b122d2c6d6905f080216ec69641ab807e2b846b28bfb193a0db4146936b0e7e140c0d5856f023a1c6416f803f144228941a7836f07961d8c425871d110e20b46ea82c306060e7c10b861d102e077c81d41ab807e3594570856f023a1cfc1a78759035e36b41e5884f23161fd426893ed172e05bc24585d30355046601f8ae30e7e327c1a2811906ca210a08ccae31ace00fc6aa811917f90d160bb93ef1b5d04661a78345007e37ac1b7885702321d8a1a2c2df007e37ac38886490eb21d7c99288c310ae19e433886a3068a375c8c585e309a24f0436c8b99189608fc31b4857848a2e62421cdc51bd6327c6b38b610ada233241bc9ff102328bc3ca8a268e37173c86e462f8e3614ca229c03f0a6511460bd8b78888b00fc1e9c3d30b1d0f466e095ef196d02be222845308a21cfc01f8589106e1ddcb0f83a3108618bc40880810cd20f44057481180ee197c366881090a74a1441f484384ee0abc183483f91ae04d40809000906f140425c858887a74fb42c4431f84c609a41e9831f21d11f5604891e089ff13a427f43c180020e5c9d987c50941038e0a680e28407053c1e040fb84061f5204bc09701f5020e12c8082820b0414263426184ca098220ec41d2cfd016628e8058898b1bcc262468d8e7e1a32116c66304590b3e02382ce81ff49b407f424d81b60932215c71308551d1e3a087468c8f1d0432341a19cb60684758483181021aac1784811811e204240ec3e102b10e3e13b8208859b1cfc40e87630cc60e3c16643a7874e2704500856113cd03c607884a88f9f1b94b344457aa02224422b42cda8161402062c0d3018a1f3c166481d8e7e1bac8a98500898f1a5c347847e8403131c10045958b7611ea0bdc17b0b3a165c5bb417b971a16545be400b8336067c7aa8f4500163d72044c08902f520463ff91a88acb20742b296b69017202c408857b0ad233da417c2af235a01dc11a482b9056204c54a85a5156120ae55e8ac90b3e2a72414d5b91052168c2d08d0a9053345c2d28d74903b159415c869508f11e9630b86150d2e1a3caf441a7aade07aa0d0c19b03063a4a0cac81d034e06548128187201d06560d081952001069e40e81a703321e9240ec81d20360684825481d834e433c0c1909a8fdf054c0a39072840b) (q (ReplayFast.packedGroup 6 0x327c62582a91b21085e10b876482bb0d94312881a821b0574086403d822610fc01e8c0716e631fc39d81f70b661b1c63887110af612bc1798c870b4213743c8823d120e241462f8887113e14b424a853b0c0a19dc28188330ef90bce638857b0e2226540fb85b30eee027c3c88909120a49142969355162e0bcc1a792df0c1e1e0c18792cb100e0f6c62f820b263e3252179c77d0d524b2c62f403d807a30a439a8b8305c60d6c0fb82871a7a1c442bd88ed2d764b9c3548d732596332201ec35b061e12b401e82f31842229461844ad8e661c44389870f2b5a30845bf8bd31aae0a1c70083390bc621348fb8d5d118e243411f86390f2100f60fb92cb06b612b4171969d16fe00f465e44ad83ee4b2c187835b0b662db46108c15050e15ec42f86a90a1e0b6c93b8ba302de0ce49c3967909820c7caaf94db2c9a102429385f505e2076c063874c88eb12bc1ff445b8dba1b5c36f886f0a810ffe3b982df0e324df21eeccf1198601b460d42b185be15f2089c2b11b220ac46c782b1022610fc63f83dd06b635cc6848d870b461cc48c28b8287bb31fc1ad8d870c1a1cc46848d3d0e2215ec61482e308b623b2158c2b107ba37aa08ccd6d1802196c08c8475099d0f761588d67193e5a7462542b182260ac46968ddd1892156c5cb43db86ca08c440342b182260ac464c8c67180e156c5b942b1822610fc15883dd06b60f6c6d28c310ab62e221eec35b1a2a0f6e2b4930a877f34544528cfa856312b42d285ad06b607dc15883db0e2215ecb1f8c410c1a0efc8a3857f182a58f45b643db984235742ad8b7e85630ac41ee866707b615241ff8604895b3074b4e8cfa822710fc08984ad1b22363c6b98c7f1a1215a40bb85a306b6468c2148b82882f196420b91ec895b36442568d8e8c43197c18f44ad98fe34241ad8c2905c61cd469e87110af623b4220845b895a477c664963d17050ede66581791821044e089843e858708c42174113822637ac0898c9f0226312c154d69d1acd00f614386a90079044e3ad82c3193a05e408988390c1e1dbc0fb86150e7a0ce498485e30ec6116c32f87770b5a01741db834f1036201c3da82a9110a1fe42d289b4876f1884308890522c65a9c70083b68c4333f45bd8d25095e0a1c3058715039d0ede577895d06ca2212089c2e302f21ccc3b786a302260edc1a98bd717922fbc257887f0c210ede399876f076e184448291631c02593c31043b7979233f45bd8d25095e1c6414383b68d471ccc36285a51a6118865b58b81095e576a161c7330ede21ac161860f061e1cf419c8c670bc61d8c6388611192a21f4324857b095e242448389050c161a8c47092450a5a1df416d8621069e082c18b42c3861e044c161486b86b60b8c42f8cfb0c2224148b18e0116fd1d6e624875b10d6301a442c60f26124ac440d85270c4921ae1ad830f067230742f18611184230f448287110af61a8c98e475b8e661d6c6048c1f16de2e942d2867e8eb71d6c6038733174630745b686e38b4a081a2cfc4b702ee167c43b886a8d8b2fec38d8207172d19fe1a982068afb0474b46445ba6fe1cec37191fd08b631a463a8c890ac607e222dd37f0e760b8c03887911a9621fc6d142f385c6217c4428d4885870bcc39d92eb0e36116c25684b7095e352467d8c7123be1b142d28cbd0f2215f4161445ba5d60bcc39d867f18e22ec464a857b08b519fe39d885f2cca19fc67d48858b4247c243fc715254121f6388870f18dd1dc61b0835b17591d6e1ad877082271cf438e91ed0cb2571c2f192b1256e09d4089443f887e2b2a268cc8d09a110fe21f875a90ef0b7c386886f8ee651d2435c1772bad116e30586a308b5217e2bd91968eb7323c6e1835b0eb5105e95b84168f371c7cb164019803215320ccc79b10bd061e0cc8187031a40a20ccd013033242323f4d09f0fd2434a434c73b05c623822e8c5d11d5d219ea548ea2840f081c46c4865847e069a42ec85d0c21218e9ae916522bd2186a8587f88f071bf4378878290bf40647c7818b2101200e7e19059032e437a3fcc7f9100521768b284288ff31fe47cd81991ed91d6e6e18d510af61d6a0f0c60b0e2a0782377c6e70dde1d8a3c1c6ff0c9e595a122cdc3191e2e3c5f3932304891a6e06987828d231a4434d847e8633183c18c88598dea1d8a18fc6eb0de61d8a130c261063e43d412f910c8eb735ec6e18d51186e58fc64745e19b3a05dc64942298452473218fc267063d101e0008397080d173e1328267223d12a603e8075095111ae2e7846b0bc1173e23590e30b9e436a3aac75b0eaa1c0a2f0c5e10b96437a40ac6190c2e1c7c8e840af815e370233fc9050c2110fe01f83a4848319fc40a867f06b60d845d740af848202bc21f8569190a05e461741939f22064c841435f9506336cb3a8d5286b30d6442c835f245d0d665f48baf06b22bda42ccb5106a23242421c55d0ade352240bc03f073d125e53c8ae106b2291a249c49709260e2a3f7c1e914f11f5e0f48b1706ba2ec2391c72310711e7e399873514c91e2e50d8bb306b630023b8c771173d1c6e96f8a6115c20d5453c46a58caa1da233cc0ed272119c603c924c8c6f0ce497a45718ae2498c6b642f38e221c3c3898bd083eb0bcc15f81f50685179e98186f522e10ffe1ff83f9072917961ac835f14a1176e2f28f348b93) (ReplayFast.packedGroup 6 0x1c402a802c8137158c1654055aac21614b4392c122ea0d3c04d80cd01ae158c08587291ae645d41a7858525820152066cd1502ee158c214870719e9026e143809b01ae0b2c085811b1ae5026e08c8d1502ee229404d8bc30e520f92016c071005a1554953803f2d0e4ccc066813303d2035a099c563275215e466296e11645035ead9816d02ee34d45e696e11669033606685630af232aa066cbc119f22cb41158ca6805b01c4363803f02660d3c1a98357233a033406b817102261ca401681e51ae500b60168bce82e300fc363828702e21ca468a81770822573411e9209081e228a0b8c8291a2e26cc4d881d51a45035ead9811901ae05dc0fc85a3091504ce0898729035606b408d813302ee35ca099c287091e35ca08dc70b0e5205e4257885d0b4a1424308817502e2241c4828887111e5994af896332552139427382e502360ef409941ad850e0efc6809623195106ae08c95a102db10a442e91f71a6a2434724411999ee0aa467a4113807e20e2085cd751a2e2d24b708be281af2f341b58b34819b03345f281770ac613741db40cd976a0dac58f409b850e13742478d0a80e316b42c081f7007e121a02bc72d0b3d015668a8b890dc62f8201ec6d108b5008e01e8023193900b639985a10479008e01e8023189210ac41c4023887e044c01e85b30232008c24d8495005a2a342c682f305c612b402a8287244608fc93085fb0a4e015c03881290056009412990912166061405b8fa480e3065408f834f2a2256a49024057ab3a19e49ca8253034d00b621f81f7007a10fc08980230eee126408c802d00ae1da4aaf8649094e026c1c181c92ad226fc92a83db28e605b432a895d12ee0d4c038409b972e0d3c0b7828706922134463809b189101c60b782870692213446380710137211c6ee4071988a308c6168ba50c1a488c23a40578652015c19c895d130a285c4bb835319e500b624a85f50a4e59e4a7293950cf219cc016836f063d00b62fa96790a4e4e5424a86790ce605fc2d995a50932126c1088071071a20c4016828906d901c64ae89851396285c4d4857910c900b624d8527093208442fa94e50e0216cc1c6838f0d09008e21f8113007a008c0fb81190b66180c2aa82f3005a12b202acd8b1bca01c46d3402d850e0b8c2d986030b1a181429287a50aaa1544192802d00aa0e2c304802f0192026c13d864907060d3c700884d118e211c6c58de52616369a04dc6ef019a026c1398371100d0336097809b06e21894a0180f681370e0c1a78deb1b1e0bfc6d6402f805e11ea02ac0c72b5600be13581da805b16cc302837f2bce07342094023887e07dc08984250eee10fc2d98325007a04642a892cb0c0a1e94292802d00ee0cfc01786490ea61d64011827b04ee01741c1834f00aa088c17882db0e021aec3cd816f039a0e54a0483b90d7a035c9118cd31bc901562d9829906da4c5ca888564805f01dc19f85b30c0a14949658551064a046418f84a7272a4e44017860f02ba088c18c876304a60d3c37a827906361f441058d6519d637543d58b5e805f042c9ca816f039a50243439221064a1dcc23d91bb2bce1034017923704a601541c187f9058e18941248347109a212c40c8d8f0766026c36780cc813757d411b88e080ab1a54343834f06e20db41a382b91096082c6b281ab17f500b621f81130b66181429287a5259615443bb8325007a046430480c72b56502428391bb0772579c13586950d7a00a401684bf03b6536c0b7809b00aa19243a987590cd204ec14c93b705b6057418380b90ff206b491182378f1a37920d6c0d706ae2c2c5778b5923ae4854b5f40d7868e213446386351bb9026e19c87570eba0a6202ac43f022600f42d986050a4a0c9430480c72376141c20681192b5609ac0ed816f0c06579c01694db04a211c401485510aaa1d0c02a8773089206b43b186f50e4e026c8b8838324420b1c16b87ed04921fe41a3884d109620646c783b3019b115414295e316ea30640e58ce6813703341a783710aae27bc04d80b9051a0574910834701ae213a0d6c43f022600f408c85b30c0a14941928609018e46ec283840d246e56ac13581db02de579c01694db04a211c401780290aa21dcc382860f244208dc0d68383057a1fb43fc8249068e212c6c783b32bea23843118de48767137c25790711702308c11f8d5e84930d4c1ab8afa835b10fc08985b3007a183c91086030c0a0464ad595e7005a536c13584490a4a031c8dd81db02de03342aa874300aa0d3c1b68371068e0a342ab89ef109e026c06bc7f5035a07ac3fd87fd0f6e209c16980d684371b2c1e4865d2c85085e307821682c71c7c2ea41198d961cf4b1c85b303ee058c10d849b092a12641c58a8d0b1a0bcc30084ad0d0a197c321876304921c1430791cd069e38044258887105a0ecc6ca937102310ece6b28d8f114a36b210dc5b303ee1b2c39e96390c2a180c302858d0a4a106c240927f071618241e785e30cbe0ecc321876304921b9c30791cd06da1ffc10d41638d961cf4b1c847f093612641c584cf26121da4aaf865f094e0204a3981c902c5133e365873d2c7217d4342862129c911fe21281f70d961cf4b1c85b308fe181423c80c70c1214941e7838b0cbe0c7c32182490f3512b61718b9d170a01c45c542f3985a31445b78c33055305dc26e403d807a))))) (q (q (q (ReplayFast.packedGroup 6 0x10403f8023007e144c697407f80fe2fec03f80230f2a2ff203fc1ad013a01fc011809d0f2a008c2cd873302e9027604e8d90815331dc6458505080102766f58023013a1db464f82df0b7e4f046b3860d0e6e09b204ec023013a359c389857507762d8444388f9188d0276011878b0e2615d464f8d670a0a12bc1dd809d110e082c47c842f0b5e375a03fc07f0045010602080a90046144c5fe40c986ae0a1405286ad11ed02a602080230152144c6c840a98082008c2898041031e058c1ae811b004602a4396870d193e36bc2ae80c8815336cc2ae80a882c7046c011851303562d345b18b1b0aba062208dc1ad004616fc27c81630a2616e48e185c502da327c062886d19da3954052811b1c19058e01185bf09f216e45a08b610ede1e5c399859b16722c6479b8162835b008c2df92f4815336cc65180a916c5032625b82df02ee03220d5c6410f85063e02080230a26010401185bf25ea3644b43836909f217242aa8bfd193e0d4c78480c4831312dc2c981770e5a21dc29e416d8ade15cc66140c58ee620e41588d6680830104011816d004601042cd8733007e03120bacb970cfe32720b6c03f00fd058e16f826c818b1e545cb8c9d0cfe2fea060c2c1018901fe3ca8d8e80a71e545fd404180a6008c03f8d91007e05b46d78041176630040b18afc808300fc6d7804102da030464f8b6102c75b740bb87ad289903066528b6501530b7c1428177069647e4a2640418082497c1b08afc80ff014c01f85b9245a0db401185bf00fe35540548a2f02ea04ec06085bf067e0d042498435031103060db85bf07061f8403d852b0d4902a601185bf007e16e403f8d55245a0db421287770ea2154cb3c86eb0de6041c0548a2f02ea030409d83410926058c0c4c52b226504ee38e813a8183030409dc6612545030601f836d0532030407b94e9089a11ea060c0c1086a198c3b340a98de61b2c10d963909020e2c38486f30dd6030421a865f0ecd01fe2dc803f145e008c2df887b2b5e0db46aa81ad0b1e1c94a39817500f201fc33086eb0de619cc0e6874f0ec1014e01f8d9100461e2c02980a8819321bca2640a982da1e2c07d80a9193e36bc5cc8c4b1c0205dc2c991a2815305b46528db502ee32943ee8db480a736440c485b9004616fc5178d5502ea08b4128818f004616e40ea85bf1aaa05d4116871d145e03240be84250eee1d442a3805303560bac38f83ab083a4feca0883c70eaa04ec21a838308d611cc15040538192151c0c480230b7207542df8d5502ea08b4128871d145e03ec3a881e50f36089c20180a90dea19246b384af00a6329460084d11739014e3b687111732312c029884883cb10943bb83ab083a4fec15182af08e6117a0eaca2f0192008c0ea94e50ae206b437981750d6618a20eac0230b7e163a0c4c0c90d96086c39e9639031206b62dc80230b7e15c42c794730e4a058c2b69187052e4e441a28b4282c71bac0f980c1070d03262dc8425004616fc43d85532cf21bcc25f855502c603242a98701145e05d42ea822d04a2100a064c0c9084106ae14482272635058e35c85b9084a1ddc36591b72c720a2c1448162831f53941c687010805062635c817f02fa16e421287770d9646dc144838d0e3e151c1e7829f088e11e20bacdeb173605c664f8deb10ae2ff20b6c5750aba36d2099d043212e063c895411d823a168c2d08d08823b34542d28d72823702e49f080ba8233046408d819b0312401a08dd6032081046684090c5031e4062084c109208243140cb8fb0821353ac0cd819f1ec1035e7d79595217d033611f86bf0c1a0b7439980cd11be4e6441a84e1064d033636382dd25f2562a038d5690ed10106600835d16c9008e0388c9f00e231fc21f8023005a01c42d981f7251e00fc3b780cd008202ec06b8c8716e631c462f8b170b42104417d86c7050602943568e1323b5035e2d981f7251e1ec404f8118819b0334641876f007e31ac1b58bab023a32042d981f726860da494787210f52315c63e8c790c1611dc60184b107be220a066c5b303ee00fc9a18369251e1c843d48c871072317c3918c95256631c2038c02d004601c421f403d882208341ab803c80e300fc03880cd0e4600fc41c806d0e520f94614803f107201b429a85a101ae2e8a066cd67007e0332038c03f021201c441c842b186101c62d98581084a45a4b3c91c32d5201c40bf86b70172470c2c0803f0f6220e42158b0917461e9c60a41099a9216cc2c084252d52567c2c092a71aae00fc3d888392d0a2f4a038c6fd02121314300404189a64f7a016c02d193e00b463f843f004600b401f807118e2319c02088a1110e158c41c95f1023a2ec49a3969118be4acc64a41198b0216b42a79473023101c60388c86823307dcb4395af168500b6011802d087d042e01f872281af4f2cb48883902f2142460a8c3d225a30c2066d6591071015e6588179181901565ec8d6b1a9a33fc1a98056805b00b401f8839007710ac5b6402d80e200b46b3803b0b0a55849609175254e2ffc1a780552d0e1b2414387731b5e05dc19184150ac6228c453845b113a47dcb3d82df15fa1a9c5f840559a1e015468d403b9ace0a1c69786c90ee600fc6d783230f5a00ec1a7919d07ba1ef46eb403b9b5e05dc01f83dd2b1e1b7c16f803b0d424ca45fe40559a662f2c39683e4805b) (ReplayFast.packedGroup 6 0xccace83690f024ffc11c93e501ea005c12a80cf089205bc2df803f069e135c41c87230e5200ec36380d10136200c144879104f21d2c4848905248a458c59887a081fb13a4278880d098e06aa068c0cf262e050404d83ca805f00c4020809d023200a4071838306d200fc1a7811f03321dfc01785f501fa063c091402f823e16142c082e1033207f42df84d727ca1814068851b1072026c3a589ef022a08440a891ef096a00bca9081d30271046601880c9807e029a041c0c919d900a6071809d070600c41b4803f069e010404180292b7e087cac280ed0506081424a809b90721c8c083842b078a30c460e809b1841041e64385a318cd00a60188041013a0e0c07180830b7e00fc1b4810729d21dd4301877f0f02161405d95af017201dc0ed8029004e00940dc84eb281e13d4a7d93ff0466092c381933b04c240b42a18d27295620e401d8119030605349188e8082331fc474e4083808200fc1b483a51072020c150879702320a0c6d78c9f043e0a3a083c121020e0e92090c46b043e0df2083c605043e1802071c031017b00fc02085b1014f20e429b80a18f2e1c8a041c839010614da04ec031007e0274a39918f0082076c053806f0e824dac21380a10c09029e8c781db0082041c9b5842709f61d040508296813b0104018936b0b6216ec053803f013a0e92053c4a9025d02760908839010702743cb832b189500de2d580cf0892069c0bd4031806e00c4020808303920a7c06e4083806216fc01b838306da0a3402084d701ba1d0c39f851d035e086414f955f0eca1c7427b87690c02038c1cc81d3281602f409f8151019e07f40cc82e1014e0a742318ce903f618c404181631fae48ec7a781851fb1020e12c82c10106090c4078824814f09640d48381014e1fec160884102c648ec0d041a980663f5c0918083059e0fac412901d2156210410141a19fce080c7e5413f889a52c43ea858c822b1dac33640dd90721c8c187809481831d040504031806e0e0c0208031039206a497a4031806e0e0c1b6828d00824bd439f81af000611140d4955f0eca1c740ff88e30ed2038c8e4809920fe047c0d081190ba20df409f81d30dda02f415282af07b2082401880a908c2037406040318566023c11b8391006100de1c1836d008216dc2d885bb03ae074401b82a90e7e000c222955f0eca1c7415187690132047c0d085d10dda02a405e83fd054a0abc1598115011e08dc104864724dd00de0e881d903ae01042dd85b10b6e0e0c26b810705521d0c39f8003088a1d9438e84fd0ed204bc0968099067a1b9c374940b017a12a4189803703ca10ec27787a307e607a41f483ef22850aa602085b125e9041e37586f90de61bf408342a38e7e557c27e42a1aa9e56fca80846a834f14bc0d3429f8a3a347a0d4c0031a3d069e80b9019202a3f2434d8ff682f70e741e08109034e1a6c2d5413387a60652088c533084d02be1b981bd038207140fb8041015e06bc53e817b02660904205878a815f02bc0d4817b04821e2c08887970f2a05dc650417ba27a440c0bd42998c020df41d241398332112409c415989e213fa09cc04704ca18ac14c95ed0c4e0e1429f829f070205643fb83e30fbe04e47fe818320c90a7e8318321107e1f9c3f2884510aa0cb4a8d901f05f242b214cc04704ca18ac0198299070205643fb85590fbe04e61908138853300cc83190d510a50a5e23583a485170cc427d4037807200dc87d4075825e04b403a952e82f711440bd8b870b462e420d7c73f00dd06a60d49094815f0fdc05741118ee206ba06bc0d72b960442144d10b1fda4484879803711e1044608890be84a3053c12840aba19202ac8694283a7da4b220cbcfa32062065c85840aba16242a40558f9084f30b4c8e9882507c60fa42ac87e311ae4142136d0a5215e095c853426b8e7e16dcb3b84b9039213ea129d18f01ed09460a48ffa8493463ca3981da82a3054483e4237854a0acc34f422d806212ecb0341ab86fe13a40d583d68457109c028864c82673fd483d910722361a6c09942278dca1bac27b42238dca1bac27d420da23a41040c690948353419c7ed90930d364242060cfe3018242ca0c9c6af0daa06a40c941eb908635442b18d9883d307ac3fd92191fe61eda0f2cfe3216641bc862869b2175063e0c78f69030a40320c7c19703063e0a0a8c1511eba06148014151832e060c7bc40e381c605440c741d5806a00dc81541ad9c0a3a940cb8e4c818b031483641ab8c2a203203fc2530e8218fc03f418fa186053c0a9902282c73d440b18fe0817f02fc8664189ab3a193409f8180830f3e5c0d1902282eb148c2908080808701140218fd282db19743e64163832e3f3208dd4c31d4504463dd9018818b3fec0cb8f72817f41240cb8fb4815318ec3664097830e1fa204ad6cd1ac900ee01d8b7280ff185404a81112ac61d1c04b86c080df04bc096936b00dd01563198dca8083010402a807e80830104016405580aa1e5c6c8405580aa01fe089807e80ab008c02a809d8f2e2ff202ac07f007e02740118041017e20e42df85bd007e13e42cc850d0e5a3cec3cb80a905be058c02a40bf80fe00fc41c807f007e008c2df84f9008205d40628583023602fc6b340c58a1a16fc250816d06763c9c0628c9e82eb1e5c01141638a0a3cdc136411ba8e604b42609176813b)) (q (ReplayFast.packedGroup 6 0x11c0228e66817b02bc2df86f10dfa1ba43b0876504fa02f407481670b8213dc01140bd8dd21bc437f86fd015e595c30280bd01da1134060858c819f00fc2c640c58d3234ac33a40c390ce52a473d818d1c790306ab09341017502fe12f82591d6d02f637886130c2a1ba43b095bb0c0d02cea61811b1bee064473d40af8b7e16c401140ab8d2e1bf49eb8a8d1d2238440c58e58814701ac03284aa814336f46e04083803e020a04ec63313ad026e6e089f70c9627e204bc06b00d219aa047c08f1d3e0524731408f828e054c735408380ce04a203fc02b0251010e002836725e901061b280048077519c6fb8ea3034638f201bd43305ed00d61f083eb1e3d00c67568e8f030a383a005d1b907ad0016002837700150046a88861a801700dc0058011010619ca008c00b006e00148d8836f0325002e00880372d0e002c018800500ea00d401780bc806f00141b78011000a002ca96803f02d60d0c13a8823008200c41ba80370b0a010c9b588390a360afc2e38581033a03dc3fc84670db60734ace803b0fae026c0cb967105820a54b2d4043807e1dd415f8343017602dc13a836926821adcab8808e806f03240084035807e05ac03f4011800a0dd4020800b01ba14740018031035e00dc3398005067e04cc290816b006a03b40088678806b010401880dd035e002c28e80030266072400280370ebe19f496f87e1006a02641ea835e806b433c825910f20ea44d401a814504ce0fc48294037800a0dd4002800b01ba1d7402085210ebe14742c484b90e7e00c43bb84d5035e000c099817d02fe0e8c2ff961f2a0e54f431694130b1e10b42aa8037033a0ad43fc92dd0156174c12240378082002c06e851d000600143ae85210ebe162425c873f00621ddc26a81af026605f40bf83a30bfe587ca83953d0c5a0e2c2c7855501da02cc96e87e1048900ce675830f19d9002e02080310086181401980050c020d0401f833f006e07240054037884e4cdc02886d30b1900ce06e80410062001400591b100660dbc0e4919d04464d0c01b846710721f5c0504043800a002c8d88041006600c402181c9007e03041b78672808700c4002800b236200cc1b787f9074a172c2e98187017d002e0208033000a010c005809c808700cc0208031012e06bc01f8042812f00cc002809d0066025c0208031000a463c9488427004a039c14b4097806200140ed836f04a500ce0198031000a010405186050c0203b42aa821f2ae61134a5894a12712544401381db06de0dd409e82290186025c346813e812f025c020803103b604f4002834304ea0adcab886a10d6e1acc97e95d310721e4c0b840a3806600c40028041015e1cfc05180c5011a55cc33c83d50312007cb0a40c5888a02f2051c0af008200cc0188005014602f4046873f039209acace822a814702bc01f803108d609040028041065211140b780c10262323c61b80a31b89030639f828a817b0dbc0ca40af800a00c41d2837d08d611340fa40a18e9202fa04ec36f01ed020e1b7800480ff4bb41a1403183a2071402080310b62032201bc27d0cde01f41a14033a86e0012018c00506de01042d89437026500beadf928d2b5d00461ea8016801716c4019400580160de40058041006e0014019801110720014020802f0a3e146c00580370066004406e8371233a45d4ac387ed08ce1d2c06b402f80160dc4020800b006e0014019801101ba0e6430286010b0a00bc8ce958901ae0aac233402f843e1fb49a183f9044d004628e8219053e1da41cc804d0ca900160648041001600dc01784d725ea1d0c03f80030a46148496f8133039200c4aba865301ae1624041848d000a065c00880c4810701040058037005e4bd403f80030266148c29080310ca6155496f94150fc2020c38e8244810700dc02092f500fe000c96f8521001650543f0802f0266072439f85230062194c2c484b90a021554aba81ad02b2178c122403185aa0b5c018862480ff010497a800b006e00bc68f88e30ed20e6413d85c101d60724021c3d3023d00de0e880bd008216c42db92f50b1200dc9b58003032900de02085b125ea1d0c2db8589013216ec00584d70ed2505c34e837103ae090489c90cf226a0cf41f780df243100ce8c7812f04924dac03793e50182109a018c3a3002d00be8c7812f28e64dac0d7822300f64d0c1e982988053028441c400f810636ba005c00f001607bc0fb8041036e06f41b981c50052088c3e783fb0c5d00a693887850f0e161c34591e0801f00a400581f70082135c0db81c1037a0dcc017844514fa00c423092df2136412c7f79075221e034c0074031801606dc02081f7005e11141b9802914fa08340de80311a3e14848e48743038207cc0f780af009e4f2410892df02ea07540218fef21ee443c89f8251059a034c131912e80630714005402f801607dc97a4029a8f2002e014802f039a033c04e81c9089204640718031007e20e401992a70c0216ac084874b0b4e4cec138817b006e067c0cd800b08ca3d52019c033005e07240188041013a0464071838306d200fc3ba834f0efe1e042c085850bea56741bf8399084e4ffc02883f92a4201fc11c80d108de59c425a827e81a320e4252809b0ce244a2019c119005e073402080310eea038c302851b0706180c3bf858101fa4c5c0e48419005202742c2837f075e) (ReplayFast.packedGroup 6 0x2d4a1680ab0d12026400083970f961f1407684050752032c9d982c922d60e9c1c540cb80121d7c04c8001072e02d43e593f5292a012434483a9001a1a5c37e86150c2e16fc28e84950bde579c2a5832f01de04243a880cf023902d602483830672002405a85f5013211343af80490d321a2415d811f0c26142c07386e90f0a00340a88358816b012400486ff016a032c18b80fd8de2184c30a86e9022a1d8a065c339016b01241c18099080e012434c8689285a0adc03a86990d120124a1682b700121d7c37487850652026400680b50c262b440a58aca816b15540248009001a00041cb86130d121474b5185e9158a1e943a88a61148e2b84568881305de136a055c6990d120adc00083970c263c347758f411d8e2f541484099801a023a02cc6970dfa152c546882b1e7d01263ed804880ab000430980ca8093002402c86892aa601240558003075a205404c404980b23bac30a86170012000caf38f211d5e00041cb86f10c261ba40248f410ec64fd40a28ed917aa0152024c0010c2a185caf38f2107c20124003800d00721d7c77e81530fb102ae37886e9016a03f400480ab0bde01643449553016a542c8e885bf0c2a185c00195e7001a1d7c08d800100723abc77e8f211dd6012440e40ab815602d437886e901f9053665e8ef119d502ae070805900020e5c3e58009016a542c8e885bf0c2a185c00195e7001a1a243af84d92aa602ac464872f151a000401c8eaf1dfa054c23e40cf800200e4067411d823a3972067c007029a48a205ac00900b2000c00680b50bde033a08dc615151a187c40284951056497440540cf8d2e1bf42a58001011e12544158f3f1cba132455440b580b2003400083970f96023e000861315522b441d08a8880b3002400186f10dd2033c0b2934f2a1604a4012808f016a05640048001072e1a5c37e86890bd217d42a9805880071474001408f819e00249b58311269e02ac0b294b7011e0054a85800d0de2185430b86e92bce519408d81598fe614aa08dc6150c2e579c00080390d2e1bf42df85e90bea1e942a9847d10563aca067c009019e17d408d40cf86de1bc437480cf0ec5053e0a6814e82ab00041cb86f10dfa1bdc30986190dd23a84265414f82a6391a067c36f137e046c004836f1ba250d407081550156033c00686150c2e16fc28e85e92bce1e94397814f0c9e20aa0aac6130c2a0452067c0cf02aa0dbc37f831b007e00041cb86970d120db41568da8819f055413d8009081200041cb86970dfa149c2f48d610aa6033a0aac36f015603840aa811b801a046c0abc03f02a105561b78dd10012003434b86fd0c2a185c2df851d0bd2579c2a987a50e5e20ac0a7c00100723acc77f8e5d029e11f20a8d3690ea1052e00083972696511c30e94488013002490f4147989e1cba0a2c001072e1bc437e86f70c261ba413a8309099505067a085d91e79039e00086131c063af41498f0e8013039c004413f827e3ab42eb8eae827f177c2ed40d9800e3a7406c8df6827b130c2648e56827303cc6664133a69a3cf208fc001072e1a2430c8275261d03860038eab01c23a72004d4430012046e0068aca80131bc437480090ec9040e000803924921eccaa488011d8a3b5cabf8f3c80130024073c6f10c26185437480e70ec1032e49889250742248201ac0350001002637886e900121d9205fc5b102050026074926d0b7e02fc3448119042a181c30280090246032c00083970d2e1164090800d00721bc430a86170b1a16a42a29529065e11f408d87430012048c00093f5023e095c7628e3f290639f205fc0bf24d9031678584cd1c9502fe378811b017e023408c8375018902fe08c85bf0e8602fc09986ff0c2618646c2831d0d12085438d413380023a8c7858e4b29063a1a05fc6f1017e046e9819452817f09f4344941f1a5617041978119024616fc3a18699056e4fd405f811b29d210ea08dc121001a1d0c00080390f7248a444c8ead0236146205fc00104da02fc77493391c8502ae055922504be3aea060c79d018102f605e863d1d590026091800d0e8600047568eab001238f2091c00107d20fac7944121a98a5322065c00d0e86000400380cb1d5a3aac004c0091bed047e0068743000237ec76b8ed50012390208dc001072e4d5a08cc6f10dd206ea084c001072e184c30a8eaf1d464dd49a5877b1b9d03f69a78762801b001400686f10dd2079a071ceb329163972006c0fd01c60594204875f001a1bfc3098615021214ac0018317022b09dc46a4109a6d6038a082d511020903f607186ff0c26185400282f111a903a619c943681c71bc4981800481b7387470f81831c3100362df800d0a3a008a02cc459019d003607480af0bfa003437886e90eca049402c80d0817b055c0aa8e9e8157489476f400d817a02bc00083970d2e1bf434486150c2e038c2a5845d006e03f428e85fb2bce554c54680ab036a384472c8f3f1e563c840d98e3301b6003207ec0bd01c600dc37886e906ee1d92071c0e301fa00fc02cc001072e02f434b86890bf2116437486f10eca1d842c680d700b24a9496340fd81a203a637886130c2a1ba43b0876501cf483c94940139002216c009400d87d2003473a40bd817a038e28e80d681bf0c2c75640bd815e1bf437880bd071213ec06bc5bf00450346057860481833ab40a58e62808b))) (q (q (ReplayFast.packedGroup 6 0x44004804305a1009602a856f048e002454540158022002c00486150c26005409f80a0802b02d4008800b0012069475a814100b5004e0428009012e0144027804d002218547a08ed91e42194404e400b802203cc05a8015004a00bc0088001072e1a5c34486150c2e00cc47a800b0bde1bc43a8800900021bf401884c9006e05940099582806f0024309861500b2397a019c751001200043098031008a00ea00ac0b5005e004400083970f9600540198f310862053200ac025016a00bc0088001072e1f2c004869723a246ac3a884d3002a542c9c8804903be00dc123402f805e1d4202ac0090c26185465d4047802217449c880368067002430986152ba603141e185770ac2333a018c0090a2900be00486150c26199400880591e81009600886010c0e043c2df8751005e52dc04585ad0046004400486130c2a1994a2e8aa901fe170c0934015955633bc57285791ad1004600486f10dfa00440358015004a17dc9d781c503fd00960198010802b0044033806b0012009429980110012005401286890dd21e140218034802b004401280150012025c028804f009a1bc437e86130c2a07fc298820f13c227444ea89d70c9617349ba4015804a011c008801d002a52c401840478022002449f893d0f3224ba018c0250022019c032806900d600240218031016500d60428009012e014402686130c2a24a449e89311266192c2e140318a8a005a00ac0250012004404b806b0062010c01a94bb002900d6004809700a201343098615010a510c4e8809b0b850096008806700ca0074034806b004a4d042c28581010646a402a80170e2d0096004801100a2013437886fd006a07fc02385f5041e278401289e4808f004401a86fd0de207fc033806b001249ca01ac0110bd200ce0428009012e014402686130c2a27745068a1500e6170a009d4b70a010046008861900264d043098689265208e430a93c1001220e433287511c8a1e5c03993511d9100c6004945d1596512475a4015802a0744061401580124b6a009c00925e9004600986890dd200543c28033002202b42f587510bea002402340158066004c00880ad0bd617d42fc85bf054e0dec05e945f296e02b400480010072185400a808b02b6313c0a3820f24923624b2293728023004c01985f90bea17ac00880d90012185430986650de216fc0008039072e1a2430c86e900be4d040929329296e02f4a2f947300de08e4100815b0a2e00d4a32820f24525524018405f8bea17ac00486150c2619943a88047808e15fc24a955d0979011e2fa85eb0d1e1a5c37e94b70b1a022c2a9815b04424e5424193a480231a64344821f00220adc18683828023087c076844d06ca463c0084033802617d43a88689005e16149948046805f002418786150c26199400085152ba604ca009c013005e00cc37f86e90dfa17a4378950b2cae101c3a880090c261a2430a866500be4dac1b3858c80bf1e140248059861e574a024c407001200047988e17086600ee1878cea806700bc20380130bee00cc01d808e80670dbc00486150c26199430c804902aa0954019934106ce08e2019c0090ea20c3c30a86130cca101c00083971bb600ccae98a2528de0e841cd8eb51e62385c0a9824c8093101c37f831b008f0014047402f805e1a24374878500120372017c0130bd2002437886fd0c2a185c0178165296e4dac1b294e902e6131c03c80d509a500be1b880130ea217a42fb86ff0c26186405a836f0092011c017808d105e018a023c0130bd21d4405a836f009253a426385f70b7e000430980590b0a023c0238cae80b31bfc37486fd0de2595c02494e900020e5ca5586130b1a10b402f91bf0a220184a4d814f00b1017e37f806280930024309861526820abc1b2830f2ba650e45fd40478fa6038c23480da808b0e846ed40258f261d42009c013004a049402f402580261a24374878501960d9c002401383ee02ac0588605017e02c402381230b7e002400080390de21bfc37b86130c2a186437480150182033c6c280eb01c20c5c6278045016a517c02487b3025e04b403a807d004a0a3405b8103085a135c1c985c32ba6517429c801306c23af2070c0150c0a048c00480010072185430c80b5015e517475a8e7929fe501c03040cf8c0a1a6400486130d12185402f8665061a0adc057945d092e3c3a058c04701620e2406180cb8012000430986150cca517479e94cb1cbd02c605881d10c09031600486130c2a57da058c047018602c427140b580124aea058c08f018a02c424b4047808e02ae203800c808f011c9a7805f8012184c30a805e808f181400681d10dfe011c15382ad06f6018e18d836c808f10b409081230b7e002400083970c261854332883928be05149fa806100b2011c50591451db9016607080010072018c44084911d561f4c914400d8c0a16b42c6400980b202ac004800d0dfe03f418b936b1de62982055c6f10dd21d94004c37700110166004811902d2000c02c85fb07e9016608c800301561a24aa9800d00b2054421f40598d12554c00083970f96002400685f10f4a0162055c003001200342fb8157087d026609e800080930124134825d1d990126780825b1db9002600489bf06ea00260248383067200240b5809900020e5c05a87cb0f8a03b402486890de21a6437b942d056e04ac02480090ebe) (ReplayFast.packedGroup 6 0x2162054c77310d1027e04f81068133026424b405f8b2e017a042c5f5010902963b780cc803f007c17a405186ca0142029c05317f9028e002808c8143001404ec437159501be91683590f2a01ba04dc7d70fdd026604c835b06ae2d7a04ccb1706c63272001c003260d00063ab8000812f0ba418b408f866a4d8418b408d86062b2a045c5b703ee01e402b408783ee015a042c5f9001100d62f68034810716c402b40818b7e08746d785931b21006e25c801b0b1e468203ec663045e55f203cc51d073d00f60028aca800f001c01e405b800e016a01ac0070069015e00380568077001c01d4015800e0052004c007001101d6003817480d7001c1164069800e10d2033c00702b9019600381f080a3001c442404d800e202200dc0070035012e003838c808b001c342402d800e1892014c0070c11007e0038422803b001c04040178716001e00f8007002e10fc01f80651071005e49c804b00a2005c00e847b000e16fc016401f9272012c0288017003a11ec003881100590076003801d087e20dc01f8028803b02bc49c4007800e07dc00385b1009a0144abc8017003e007402581db00fa180c2c08180800f011449c801f003a012c02680790302076c2c889ff145e27c4003899480cb1e5c5174045838a20dc022806700d6114a00bc06700ca01a403580750106028c00b8939000a183c93d8836810716fc03a893900ca007c00e806b03a20604011804527ce12e42fa9169094901d60418085010e17cc2fc807506e61e22043c085010624e403580f1000a07141da9328810b20dc041893900a201342df85f30bf6109c011408392720014041808506ce24e4025804d03b602bc41b4085927203dc0ca844d294101f6517830f144d01e60338051009a01ac2db83a3022101d6032806b076a1ad425240738e721efa038c005149500f630786ab007901be64e8bfb06a22d7a031c7192ca10186171873510c500de2b38036800f05dc00383b10db21b843d686930d0619ecb52405f8e6a0ec43d686930d0619ec428834c80bb017428e805680bb14742d8804480b31ce402c405b88124abc04040598d8608fc40f40138026181a02bc0090c010116026926680871cfc022403b8972006c8f040398b662f7201ac5e900110086a04847b0d96579a00ac0090a4e149428e8555002a189406b877914d2125c01040158012149c292851d0aaa035c00a815d0ef229a453c8ab915521c6cb1f4015802a29a4010ca79157258fc5544015869e206c3bc92dd0069004e0388382801300242c08013004200c2009c01300420e7a009c00500120dac00485850026005401c84b1000a00fcb48803318c22ca460b8ce106ae078201cc03f253500566618c55007e32fc0bc8c0e80270014004836b002a00242c28555015e001430284852b0a104499483672d221a8401c887310e2221c29495cd2c2605bc0098477192900e621c843d074202945aa4025805e20e200ac00900421554002836b1ace56b40178014804300fc004401598e600dc59c400980122b842df80430045003602b8c528013003401c8025001215fc00a830f1b5d0056562849f093a00ea004c059004200942c68059001a17ac2aa931500122a24554871b14f21c4400a400989724fc4004403b8076001202cc025008703749838004804b00e42df80250afe008c562402581ae00342aa858d00421ddc55c8aa914f229a4b1f834f0e36125c2f3804f2612206c0128231283a195201cc05915c2016400685eb0aaa00e424a849f08861274225805b00424c1c39f81af07161d941cc88e30ed20a7c373870502da1954324813101520e0c021834f050229e4220805d155229a425881ce80bb29b45268add01f620ea02dcae315321e7c97381f880b316fc0028023262a0372000c00102190156000960a809f0004403404980021312023c00100b90116000961e8087000434f403d80021c0a01dc73f042d00e629a858c801b003406880390afe2b1201cc0d10aaa18145548ae30b6212c455c87330b6607e454c4031806220e201bc177007900d62f28a3906aa28d2019cc1502f2317a018cdaf186205e4643402f984210ac638402581d21da2010c83915c61e4c57040158d5211043be8a4b2d362a62009c11701ed00462cc830480171f0411c40098b6e162a003c55d09650006008800700420002003c01101e600ba000c011001200041cb86130c2a1864005800700d2013c028809700263abc9ba8eb513f2281482e82352682285c2ba89328027001c041800700ce01ac0058011001214cc00980350132037c2ec89c0800f005400880250016001c0438009002213e400083970f961f1434786970dfa152c22785b508ad00960058007006200243098615014200942b9856b155100c600380150016004400484f92a024bb40198eb500623cc4251916b027100c60048001086217741e8400780223abc003801500160024000839709f2540497684d7006e00e404084050f96002c00486150c26004497680331e8202847958001007600c412383a1091210cc54b81051c2100e6000801100663d041f680390c2a18640a1816502d6057c72c8efd1cea03e413481c30642093c76c403b80620024000861315160e8456940318012002ca8080111d5e011ca858030806f004400a800b00124bb401980c51e8100ce00492268063)) (q (ReplayFast.packedGroup 6 0x35c0004009802200240098375058e029c02080190ed24c24016864927820164143801480330b5405382d700ea010400c8003087d00b60168c36803301dc16b82d50026183c1ba82c70072002400a8041050e006402686c70e6a011401a85e3261201cc03a808d0042166c006958a808b013439a823f00b223bc324859b018602ac021808c803300e4004809e8027004c01c8019001202da01ec059278100660028a79013602cc0098039000a00640494039801620e200cc2c706f20dd40098071039602ec927884d10320a1c00c8005007a1cd4103859100ba000200cc01900ee00540378039008302745c74039814e380414381cb109a206401c403d808e022414d85e3017100e6018829b007200d200ac03d193d004e05b800506e20dd41bc8041002a0024009851d0001002616a82d700110106002839e80530dc41ba83170df6013c008400986f200a402b80090f9202bc000403d991e1e5401f401d803a00e62f18072805f0d9401e402d98961e5403b402780820002010cd67266200aa00ed3c10abe013200cc05317cd005e2df80bd0045000655c8ae3003a135c53c8733073e032c565802f0032024c0fb85b31496015c2928527004e00b403384af14c200e43ae8719067e005c3ab80a5008a56ac06380910a0e1a4400083cf03b61b2c01080548073012c05f83828033007401780cb15960e7c26b8a7914d2012410d8019264e01440fb803880a3125454491f3155100e61cf80cb1596005401c802e80331cf41b28051261207b40328019255d012653c8a6905c62b640248063120d012600e8a79073e032c5658a6915b2020453086bf09ae06c42d0804915890206171806310964cac5254063aca62aa2017c39f003a29e40408a61005e4c9c3898a691532020c3088681120e02a42578aa8805f0b7c26b87730126023c308890700c6024420b802f001a009a031c063004d0206525801d073e032c56581f700a229a454c855b15b1012e305860d005e178c048400d8c160032024c77706ca013c11281f7002a012a00ec0810426020452480cd016a29b453c8285018207dc00a8aaf00920074056884b2c9622dc20f9312810302d453c80811532291c04c828514d2020eb6f91d88103022c53c8aa9148e020cb6284950101020e38881e314d102062aa803880f301e4041401d81821c4400e804994da0b8c55784af01821c4441680490152594c3058add15ae1964ae3871d04161d8c19482fd03da2982024c0c10e7a2b7453682e32ca500660fb8019019610fa00cc04906e607dc21f8005037a00641bb81c5036e153404b809d000607ac04080b100ed000e3ca8003193d027602d8795173100661bc80190139025e9e48373012d00660248161272a13e400c83392a81025601f82e300ed012e2d6804a8017002c04a408d80160232056c00b015901be005806e80a7002c02940cd801622ca00dc00b0035032e00583028193002cb2040c5801621ea00cc00b0031026600580988187002c5a540bb8016488205cc00b1bb1027e0058dc28127002c535409180162b6a047c00b1535022e0058ae08113002c6f240858016363a03bc00b189101ce0058dd480db002c696405b80162e5a026c00b1bd5011e0058b64807f002c64e4037801636b201ac00b1bb900ce0058cea8063002c5af402f80162b52015c00b1ac9009e0058aac803b23e40df401180160372006c4af0e2a02a2001c795001a00742df877918964bdc008834f00060234b1f8d6680231e54006801d0b7e1de431b82ed18960b8c5168a2925ee1e641438027249e21348fb8821118e23fc2d78dd70bc64f04361823f0e7200440e58cf300e6481416286490b9e0f9c0a480d30cad009e3bc835b060500763bc8575060500363bc800c80230b8c3cc82870d8620ec8fa96a100b208fc423814904ca0ccc08088c3119620f48b187af0f8e1f7c3f58e01058a04d41ad80d326f20044044400d800a0c0a005c0c9011e4ccc0058009102e16fc02d400b82164ccc2fb8817010a00d49a3836b006214d406185bf0eea00fc089932906ce008c343868b27ca146c013800b001a011c278878f00da11e400e8032801b168c07b80910f1e01b4006801d806e027a005d59d06fe56bca85800b062a013400e809306ea03d2013c5f7006a009cad78860804f16fc011851b0bee00d4013830129b6022c015806d001604da013c5bf00461ca417094e9017602e404881db00ee19c4013802f006609bc12586450e8a08f2018c08f2666160401f8030818746741b3808e8183042c57440bf869e0ffa05ec0bf0a3a02f205fc5a9001e015a05ec39f000a1ec406e407f846a01fc11d40a38e7e00ea036c839166e2c5c0368b0881430ce4053409d81921622047c005102d022ea858129296e0ba40ed808f01c9016e011800f83ee029c007837303de07cc02d80050115003e1b981f703de07cc007803f0146016e39f8339260607b403a805b04ee025a007c1f703ba027497a80a127964ccc1b58555017a003c2f08cdd1926374c5a9400f801e2d8205ec8390f2e14da007c00f193d02de0028acb060600fc05040b59596027401f8302803b0cdc19a801c812f025c9de40b3800a2982058d07b220e0c84895408d9b22363c3ca8d7a811700fc045808c800313cca06875d000102b63958ae8810f147404340ab8dda) (q (ReplayFast.packedGroup 4 0x16fc000800500462aa2002c0030b620004043802480070084000c0070002000c04e4001801200140fb8079000100160048023000a4c540084009874a2b2c005843f000a003c01780091035002e0038acb169e4d54479918b074a10fc002873f001600ec0b78b31191d002e56580071b325b3c64740078116002c04f8007006e01dc01f805f0099002e00685b1001a021c01c40078116001c006800500ee01340648735007e025441c80a302de218c02d4007801a16dc25c8777009a004c04f859d00da459c8b5817f02fa022c002860f001620e439f8043000e0b9c00f801b079a01ac22381c70b29003600680768027005c045400d810a00fc026800b107200340198013013e166c27680370116005403680c502de018402d401580660014308890910ea21e48c4846d006200d41618073256a00aa009c0d701150036006802301150036026803f010a1cec2cd802b00260034483935d00b5004e2df8085007e013400588390b36022c00280a100e60074358813b00fa241403491632d4e00240188027103500260098375058e002400c801500f60b64020802d050e00f42958045005100f605387692612192401e40458032029c004807b06ea09cc0208015050e0dc4009802d0c1e0b1c39f87630c9201649e085e300fd00660098011262a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32189 : (runProg 6 (evenMask 217) (s32189,get4 s32189 0) p32189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h95 h96 h106 h120
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7053,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R Z5417 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2503 u128 128),Z5989,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3696,Z7296,(R u68 Z174 68)⟩,⟨Z1023,(R Z4841 u78 78),Z1023,Z1023⟩,⟨Z2028,(R Z5556 u93 93),Z2028,Z2028⟩,⟨(R u53 Z2732 53),Z6246,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,Z7586,(R u1 Z398 1)⟩,⟨Z1312,(R Z5090 u91 91),Z1312,Z1312⟩,⟨Z2241,Z5717,Z2241,Z2241⟩,⟨(R u121 Z2944 121),Z6526,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4353 u56 56) u91 91) u120 120),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u96 Z1649 96),(R (R Z5275 u87 87) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2377,Z5804,Z2377,Z2377⟩,⟨Z3204,Z6773,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,Z7076,(R u65 Z26 65)⟩,⟨Z890,(R (R Z4713 u56 56) u120 120),Z890,Z890⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2582,Z6046,Z2582,Z2582⟩⟩,⟨⟨Z242,Z3737,Z7385,Z242⟩,⟨Z1103,(R (R Z4860 u78 78) u106 106),Z1103,Z1103⟩,⟨(R Z2077 u120 120),(R Z5584 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2753,Z6309,Z2753,Z2753⟩⟩,⟨⟨Z462,(R Z4004 u78 78),Z7715,Z462⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨Z2276,(R (R Z5739 u56 56) u120 120),Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z6638,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z668,Z4489,Z668,Z668⟩,⟨Z1729,(R Z5322 u91 91),Z1729,Z1729⟩,⟨Z2413,(R (R Z5824 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3321,Z6803,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,Z7124,(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R Z4759 u78 78),Z938,Z938⟩,⟨Z1950,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1950,Z1950⟩,⟨Z2660,Z6118,Z2660,Z2660⟩⟩,⟨⟨(R Z302 u15 15),Z3784,Z7438,(R Z302 u15 15)⟩,⟨Z1135,(R Z4877 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R Z5670 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6374,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4122 u87 87),Z7804,(R Z543 u91 91)⟩,⟨(R u96 Z1439 96),Z5162,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2320,(R Z5759 u106 106),Z2320,Z2320⟩,⟨(R u121 Z3039 121),Z6694,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4564 u106 106),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1787,(R Z5363 u106 106),Z1787,Z1787⟩,⟨Z2455,(R (R Z5847 u56 56) u120 120),Z2455,Z2455⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3641,Z7168,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z5529 u93 93),Z1977,Z1977⟩,⟨Z2706,Z6170,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),Z3837,Z7479,(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z5695,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6454,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4257 u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,(R (R (R Z5189 u56 56) u120 120) u127 127),Z1519,Z1519⟩,⟨Z2354,(R (R Z5782 u106 106) u127 127),Z2354,Z2354⟩,⟨(R Z3099 u128 128),Z6737,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z773,Z4612,Z773,Z773⟩,⟨(R u4 Z1822 4),(R (R Z5393 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2471 64),Z5866,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3424,Z6941,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7058,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4678 u56 56) u120 120),Z859,Z859⟩,⟨(R u68 Z1864 68),(R (R Z5429 u91 91) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2507,Z6002,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z186 1),Z3712,Z7303,(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,(R Z5564 u93 93),Z2032,Z2032⟩,⟨(R u117 Z2738 117),Z6262,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,Z7639,(R u65 Z422 65)⟩,⟨Z1325,(R (R (R Z5098 u56 56) u91 91) u120 120),Z1325,Z1325⟩,⟨Z2245,(R (R Z5721 u56 56) u120 120),Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z6549,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z656,(R (R Z4381 u93 93) u106 106),Z656,Z656⟩,⟨Z1680,(R (R (R Z5288 u56 56) u87 87) u120 120),Z1680,Z1680⟩,⟨(R (R Z2397 u78 78) u106 106),Z5808,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z6777,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7080,(R u65 Z30 65)⟩,⟨Z899,(R (R (R Z4717 u56 56) u120 120) u127 127),Z899,Z899⟩,⟨(R u117 Z1914 117),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2607,Z6062,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3750,Z7401,Z250⟩,⟨Z1114,(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z5654,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2761 53),Z6322,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4016 u78 78),Z7724,(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R Z2289 u106 106),Z5744,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3000 57),Z6654,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z672,Z4508,Z672,Z672⟩,⟨Z1738,(R Z5328 u93 93),Z1738,Z1738⟩,⟨Z2428,(R Z5831 u127 127),Z2428,Z2428⟩,⟨Z3331,Z6823,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,Z7132,(R u4 (R u1 Z92 1) 4)⟩,⟨Z947,(R (R Z4767 u78 78) u127 127),Z947,Z947⟩,⟨Z1963,(R (R (R Z5504 u56 56) u91 91) u120 120),Z1963,Z1963⟩,⟨Z2666,Z6129,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z322 79),Z3791,Z7445,(R u79 Z322 79)⟩,⟨Z1183,(R (R Z4882 u78 78) u127 127),Z1183,Z1183⟩,⟨Z2154,(R (R Z5676 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4141,Z7833,(R u4 Z554 4)⟩,⟨(R Z1471 u31 31),Z5169,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2330,(R (R (R Z5764 u56 56) u106 106) u120 120),Z2330,Z2330⟩,⟨(R u64 Z3069 64),Z6717,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4577 u106 106),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1797,Z5371,Z1797,Z1797⟩,⟨Z2459,(R Z5852 u127 127),Z2459,Z2459⟩,⟨Z3384,Z6886,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z7190,(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,(R Z5540 u93 93),Z1986,Z1986⟩,⟨(R Z2715 u120 120),Z6186,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,Z7501,(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z4903 u78 78) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R (R Z5702 u56 56) u120 120),Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z6474,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4285,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1541 96),(R (R (R Z5204 u56 56) u87 87) u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2358,(R Z5786 u106 106),Z2358,Z2358⟩,⟨(R Z3103 u128 128),Z6743,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4625,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),Z5401,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2481,(R (R (R Z5870 u56 56) u120 120) u127 127),Z2481,Z2481⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7065,(R u1 Z16 1)⟩,⟨Z873,(R (R Z4693 u56 56) u120 120),Z873,Z873⟩,⟨(R u53 Z1879 53),(R Z5445 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6014,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3722,Z7328,(R u65 Z208 65)⟩,⟨Z1087,(R (R Z4849 u78 78) u106 106),Z1087,Z1087⟩,⟨(R Z2056 u56 56),(R Z5570 u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2743 117),Z6278,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3958 u56 56) u120 120),Z7649,(R u65 Z430 65)⟩,⟨Z1331,(R Z5104 u93 93),Z1331,Z1331⟩,⟨Z2256,Z5725,Z2256,Z2256⟩,⟨(R u57 Z2952 57),Z6602,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,(R (R (R Z4406 u56 56) u93 93) u120 120),Z660,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5297 u87 87) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R (R (R Z5813 u56 56) u120 120) u127 127),Z2401,Z2401⟩,⟨(R Z3237 u31 31),Z6783,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7097,(R u65 Z34 65)⟩,⟨Z908,Z4721,Z908,Z908⟩,⟨Z1935,(R (R (R Z5484 u56 56) u91 91) u120 120),Z1935,Z1935⟩,⟨Z2613,Z6082,Z2613,Z2613⟩⟩,⟨⟨Z264,Z3757,Z7413,Z264⟩,⟨Z1120,(R Z4868 u78 78),Z1120,Z1120⟩,⟨(R u57 Z2089 57),Z5660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2785 117),Z6336,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,(R Z4028 u78 78),Z7745,Z493⟩,⟨(R Z1419 u32 32),(R (R Z5144 u56 56) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,Z5750,Z2293,Z2293⟩,⟨(R u57 Z3010 57),Z6666,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z678,Z4541,Z678,Z678⟩,⟨Z1761,(R (R (R Z5336 u56 56) u93 93) u120 120),Z1761,Z1761⟩,⟨(R u79 Z2434 79),Z5835,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3341,Z6835,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7145,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4785 u78 78) u93 93),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1968,(R (R Z5508 u91 91) u127 127),Z1968,Z1968⟩,⟨Z2680,Z6142,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z339 4),Z3805,Z7450,(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z4890 u56 56) u78 78) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2160,(R (R Z5683 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2916 57),Z6418,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4161,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5176,Z1505,Z1505⟩,⟨Z2346,(R (R (R Z5770 u56 56) u106 106) u120 120),Z2346,Z2346⟩,⟨Z3076,Z6726,Z3076,Z3076⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4596,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨Z1805,(R Z5376 u106 106),Z1805,Z1805⟩,⟨Z2463,(R Z5856 u127 127),Z2463,Z2463⟩,⟨Z3390,Z6904,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,Z7217,(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R (R Z4815 u78 78) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,(R (R (R (R Z5547 u56 56) u93 93) u106 106) u120 120),Z2008,Z2008⟩,⟨(R u53 Z2721 53),Z6210,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3868,Z7518,(R u68 Z378 68)⟩,⟨Z1294,(R (R Z5072 u87 87) u127 127),Z1294,Z1294⟩,⟨Z2223,(R Z5706 u127 127),Z2223,Z2223⟩,⟨(R u121 Z2936 121),Z6493,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z605,(R (R Z4297 u56 56) u120 120),Z605,Z605⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5224 u87 87) u93 93),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2362,Z5790,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6749,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4636 u56 56) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1837 4),(R Z5407 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2487,Z5958,Z2487,Z2487⟩,⟨Z3451,Z7023,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7071,(R u65 Z21 65)⟩,⟨Z882,(R Z4705 u127 127),Z882,Z882⟩,⟨Z1893,(R Z5452 u91 91),Z1893,Z1893⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6030,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3729,Z7354,Z225⟩,⟨Z1095,(R (R (R Z4855 u56 56) u78 78) u120 120),Z1095,Z1095⟩,⟨Z2061,(R (R (R Z5577 u56 56) u93 93) u120 120),Z2061,Z2061⟩,⟨(R u117 Z2748 117),Z6294,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z447,(R Z3987 u78 78),Z7676,Z447⟩,⟨Z1337,(R Z5112 u93 93),Z1337,Z1337⟩,⟨Z2268,Z5730,Z2268,Z2268⟩,⟨(R u57 Z2956 57),Z6618,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z664,(R Z4473 u106 106),Z664,Z664⟩,⟨Z1717,(R (R (R (R Z5309 u56 56) u87 87) u120 120) u127 127),Z1717,Z1717⟩,⟨Z2406,(R (R Z5819 u56 56) u120 120),Z2406,Z2406⟩,⟨(R u64 Z3276 64),Z6789,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z7115,(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,(R (R Z4754 u78 78) u93 93),Z915,Z915⟩,⟨Z1945,(R Z5492 u91 91),Z1945,Z1945⟩,⟨Z2639,Z6102,Z2639,Z2639⟩⟩,⟨⟨(R Z279 u78 78),Z3778,Z7428,(R Z279 u78 78)⟩,⟨Z1125,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z5666 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2789 117),Z6354,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4036 u56 56) u78 78) u120 120),Z7759,(R Z518 u15 15)⟩,⟨(R u96 Z1433 96),(R Z5154 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2302,(R Z5755 u106 106),Z2302,Z2302⟩,⟨(R u57 Z3014 57),Z6678,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4553 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1765,Z5356,Z1765,Z1765⟩,⟨(R u79 Z2442 79),(R (R Z5839 u56 56) u120 120),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3355,Z6845,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3632,Z7160,(R u4 Z151 4)⟩,⟨(R u4 Z976 4),(R Z4791 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z5524 u93 93),Z1973,Z1973⟩,⟨Z2694,Z6154,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z346 4),Z3823,Z7468,(R u4 Z346 4)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z4894 u56 56) u78 78) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2194,(R (R Z5689 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z6434,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4237 u56 56) u87 87) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,Z5185,Z1509,Z1509⟩,⟨Z2350,(R Z5777 u106 106),Z2350,Z2350⟩,⟨Z3092,Z6733,Z3092,Z3092⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z4605 u56 56) u120 120),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1815,(R (R Z5381 u106 106) u127 127),Z1815,Z1815⟩,⟨Z2467,(R Z5862 u127 127),Z2467,Z2467⟩,⟨Z3417,Z6924,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3684,Z7279,(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4822 u56 56) u78 78) u93 93) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2024,(R Z5551 u93 93),Z2024,Z2024⟩,⟨(R u53 Z2725 53),Z6226,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3876,Z7528,(R u1 Z389 1)⟩,⟨Z1302,(R (R Z5084 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2237,(R Z5711 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2940 121),Z6510,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,(R Z4345 u91 91),Z619,Z619⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5261 u87 87),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2366,Z5796,Z2366,Z2366⟩,⟨Z3158,Z6766,Z3158,Z3158⟩⟩,⟨⟨(R u96 Z804 96),Z4656,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1851 68),(R (R Z5412 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,Z5974,Z2495,Z2495⟩,⟨Z3470,Z7042,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7055,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R (R Z5422 u91 91) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2504 u128 128),Z5990,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z175,Z3707,Z7297,Z175⟩,⟨(R u53 Z1027 53),(R Z4842 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2029,(R (R Z5558 u93 93) u127 127),Z2029,Z2029⟩,⟨(R u53 Z2735 53),Z6250,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,Z7593,(R u65 Z415 65)⟩,⟨Z1313,(R (R Z5092 u91 91) u106 106),Z1313,Z1313⟩,⟨Z2242,Z5718,Z2242,Z2242⟩,⟨(R u121 Z2945 121),Z6538,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z653,(R (R (R Z4354 u56 56) u91 91) u120 120),Z653,Z653⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5281 u56 56) u87 87) u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2382,Z5805,Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z6774,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z7077,(R u65 Z27 65)⟩,⟨Z892,(R (R Z4714 u56 56) u120 120),Z892,Z892⟩,⟨(R u117 Z1909 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2585,Z6050,Z2585,Z2585⟩⟩,⟨⟨Z243,Z3738,Z7392,Z243⟩,⟨Z1107,(R (R Z4861 u78 78) u106 106),Z1107,Z1107⟩,⟨Z2078,(R (R Z5585 u93 93) u127 127),Z2078,Z2078⟩,⟨(R u53 Z2758 53),Z6310,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z464,(R (R Z4009 u78 78) u106 106),Z7718,Z464⟩,⟨(R Z1363 u31 31),Z5130,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2278,Z5740,Z2278,Z2278⟩,⟨(R u121 Z2979 121),Z6642,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,(R (R Z4497 u56 56) u120 120),Z669,Z669⟩,⟨Z1734,(R (R (R Z5323 u56 56) u91 91) u120 120),Z1734,Z1734⟩,⟨Z2415,Z5826,Z2415,Z2415⟩,⟨Z3323,Z6808,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z7125,(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R Z4760 u78 78),Z940,Z940⟩,⟨Z1952,(R Z5500 u91 91),Z1952,Z1952⟩,⟨Z2661,Z6122,Z2661,Z2661⟩⟩,⟨⟨(R Z303 u15 15),Z3786,Z7439,(R Z303 u15 15)⟩,⟨(R Z1151 u31 31),(R Z4878 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2147,(R (R Z5671 u106 106) u127 127),Z2147,Z2147⟩,⟨(R u53 Z2819 53),Z6378,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z546,Z4125,Z7808,Z546⟩,⟨(R Z1444 u91 91),Z5163,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2321,(R (R Z5760 u106 106) u127 127),Z2321,Z2321⟩,⟨Z3052,Z6702,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z740 79),(R Z4565 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1788,Z5364,Z1788,Z1788⟩,⟨Z2456,(R (R Z5848 u56 56) u120 120),Z2456,Z2456⟩,⟨Z3376,Z6871,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7173,(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R (R Z4798 u78 78) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,(R (R Z5531 u93 93) u127 127),Z1982,Z1982⟩,⟨Z2707,Z6174,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z361 68),Z3839,Z7480,(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z4900 u56 56) u78 78) u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5697 u127 127),Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6462,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4265,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1520,(R Z5191 u127 127),Z1520,Z1520⟩,⟨Z2355,(R (R (R Z5783 u56 56) u106 106) u120 120),Z2355,Z2355⟩,⟨(R Z3100 u128 128),Z6738,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4613,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1825 4),Z5394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2472,(R Z5867 u127 127),Z2472,Z2472⟩,⟨Z3425,Z6942,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7062,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4679 u56 56) u120 120),Z864,Z864⟩,⟨Z1865,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1865,Z1865⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6006,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,Z7304,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R Z4846 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2052,(R (R Z5565 u93 93) u127 127),Z2052,Z2052⟩,⟨(R u117 Z2740 117),Z6266,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,Z7640,(R u65 Z424 65)⟩,⟨Z1326,(R Z5100 u91 91),Z1326,Z1326⟩,⟨Z2246,Z5722,Z2246,Z2246⟩,⟨(R u57 Z2949 57),Z6550,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z657,(R Z4389 u93 93),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5290 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2398 u78 78),Z5809,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3209,Z6780,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7085,(R u65 Z31 65)⟩,⟨Z901,(R (R (R Z4718 u56 56) u120 120) u127 127),Z901,Z901⟩,⟨(R u117 Z1917 117),(R Z5478 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2608,Z6070,Z2608,Z2608⟩⟩,⟨⟨Z251,Z3753,Z7403,Z251⟩,⟨Z1115,(R (R Z4865 u78 78) u106 106),Z1115,Z1115⟩,⟨(R Z2082 u120 120),Z5655,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2762 53),Z6326,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4017 u78 78),Z7727,(R Z490 u106 106)⟩,⟨Z1398,(R Z5137 u127 127),Z1398,Z1398⟩,⟨(R Z2290 u106 106),(R (R Z5747 u56 56) u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6658,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z675,Z4529,Z675,Z675⟩,⟨Z1744,(R Z5331 u93 93),Z1744,Z1744⟩,⟨Z2429,(R (R Z5832 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3333,Z6825,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7133,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R (R Z4780 u56 56) u78 78) u87 87) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1964,(R (R (R (R Z5505 u56 56) u91 91) u120 120) u127 127),Z1964,Z1964⟩,⟨Z2668,Z6130,Z2668,Z2668⟩⟩,⟨⟨(R Z330 u87 87),Z3792,Z7447,(R Z330 u87 87)⟩,⟨Z1185,(R (R (R Z4885 u56 56) u78 78) u120 120),Z1185,Z1185⟩,⟨Z2157,Z5677,Z2157,Z2157⟩,⟨(R u117 Z2844 117),Z6402,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4149 u106 106),Z7834,(R u4 Z555 4)⟩,⟨Z1472,Z5170,Z1472,Z1472⟩,⟨Z2342,(R Z5766 u106 106),Z2342,Z2342⟩,⟨(R u64 Z3070 64),Z6719,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4584 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R Z5372 u127 127),Z1799,Z1799⟩,⟨(R u64 Z2460 64),(R (R Z5853 u56 56) u120 120),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z7191,(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R (R Z4811 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,(R (R Z5542 u93 93) u106 106),Z1995,Z1995⟩,⟨Z2716,Z6190,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z372 68),Z3859,Z7508,(R u68 Z372 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5065 u87 87),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2219,(R (R Z5703 u56 56) u120 120),Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z6478,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4289,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1544,(R Z5206 u87 87),Z1544,Z1544⟩,⟨Z2359,(R (R Z5787 u106 106) u127 127),Z2359,Z2359⟩,⟨(R Z3104 u128 128),Z6744,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4633 u56 56) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),Z5403,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2482,(R (R (R Z5871 u56 56) u120 120) u127 127),Z2482,Z2482⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7066,(R u1 Z17 1)⟩,⟨Z875,(R (R Z4694 u56 56) u120 120),Z875,Z875⟩,⟨(R u53 Z1881 53),(R Z5449 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6017,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3725,Z7339,(R u65 Z212 65)⟩,⟨Z1088,(R Z4850 u78 78),Z1088,Z1088⟩,⟨Z2057,(R (R Z5571 u93 93) u127 127),Z2057,Z2057⟩,⟨(R u117 Z2744 117),Z6280,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3977 u78 78),Z7661,(R u65 Z431 65)⟩,⟨Z1334,(R Z5107 u93 93),Z1334,Z1334⟩,⟨Z2258,Z5726,Z2258,Z2258⟩,⟨(R u57 Z2953 57),Z6606,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z661,(R (R (R Z4407 u56 56) u93 93) u120 120),Z661,Z661⟩,⟨(R u65 Z1700 65),(R (R (R Z5303 u56 56) u87 87) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,(R Z5815 u127 127),Z2402,Z2402⟩,⟨(R u64 Z3265 64),Z6785,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z7103,(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R Z4725 u127 127),Z911,Z911⟩,⟨Z1937,(R Z5486 u91 91),Z1937,Z1937⟩,⟨Z2623,Z6086,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3763,Z7419,Z270⟩,⟨Z1122,(R Z4869 u78 78),Z1122,Z1122⟩,⟨(R u57 Z2091 57),(R Z5663 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2786 117),Z6338,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4032 u78 78),Z7754,(R Z514 u15 15)⟩,⟨(R Z1420 u32 32),(R Z5148 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2294 u106 106),(R Z5751 u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3011 57),Z6673,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4543,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1762 u106 106),(R (R Z5339 u93 93) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u79 Z2436 79),(R Z5836 u127 127),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7148,(R u4 Z144 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4787 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1970,(R Z5521 u93 93),Z1970,Z1970⟩,⟨Z2690,Z6146,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z340 4),Z3806,Z7451,(R u4 Z340 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4891 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2161,Z5685,Z2161,Z2161⟩,⟨(R u57 Z2917 57),Z6422,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4165,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R Z5177 u127 127),Z1506,Z1506⟩,⟨Z2347,(R Z5772 u106 106),Z2347,Z2347⟩,⟨Z3086,Z6727,Z3086,Z3086⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4597,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨Z1808,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1808,Z1808⟩,⟨(R u64 Z2464 64),(R (R Z5857 u56 56) u120 120),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3412,Z6907,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3674,Z7244,(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4816 u78 78) u93 93) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,(R (R Z5548 u93 93) u106 106),Z2009,Z2009⟩,⟨(R u53 Z2722 53),Z6214,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3873,Z7519,(R u68 Z379 68)⟩,⟨Z1296,Z5076,Z1296,Z1296⟩,⟨Z2224,(R Z5707 u127 127),Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z6494,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z606,(R (R Z4298 u56 56) u120 120),Z606,Z606⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R (R (R Z5231 u56 56) u87 87) u93 93) u120 120),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2363,(R (R Z5792 u56 56) u120 120),Z2363,Z2363⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6754,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4637,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1838 4),(R (R Z5408 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2489,Z5962,Z2489,Z2489⟩,⟨Z3454,Z7027,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,Z7072,(R u65 Z22 65)⟩,⟨Z885,(R Z4706 u127 127),Z885,Z885⟩,⟨(R u117 Z1900 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2560,Z6034,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3732,Z7358,Z228⟩,⟨Z1098,(R Z4857 u78 78),Z1098,Z1098⟩,⟨Z2065,(R (R (R Z5581 u56 56) u93 93) u120 120),Z2065,Z2065⟩,⟨(R u117 Z2749 117),Z6298,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z453,(R (R Z3992 u78 78) u91 91),Z7682,Z453⟩,⟨Z1338,(R (R Z5114 u93 93) u127 127),Z1338,Z1338⟩,⟨Z2273,(R Z5731 u127 127),Z2273,Z2273⟩,⟨(R u121 Z2973 121),Z6622,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z665,Z4477,Z665,Z665⟩,⟨Z1718,(R (R Z5311 u87 87) u127 127),Z1718,Z1718⟩,⟨Z2407,Z5821,Z2407,Z2407⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6790,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,Z7116,(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,(R Z4756 u78 78),Z916,Z916⟩,⟨Z1946,(R Z5494 u91 91),Z1946,Z1946⟩,⟨Z2645,Z6106,Z2645,Z2645⟩⟩,⟨⟨(R Z280 u78 78),Z3780,Z7430,(R Z280 u78 78)⟩,⟨Z1126,(R Z4874 u78 78),Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z5667 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2805 u120 120),Z6358,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z523,(R Z4037 u78 78),Z7760,Z523⟩,⟨Z1435,(R (R Z5156 u106 106) u127 127),Z1435,Z1435⟩,⟨Z2316,(R Z5756 u106 106),Z2316,Z2316⟩,⟨(R u57 Z3015 57),Z6679,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4557 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1768,Z5357,Z1768,Z1768⟩,⟨(R u79 Z2445 79),Z5841,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3357,Z6846,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,Z7163,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4792 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R Z5525 u93 93),Z1974,Z1974⟩,⟨Z2695,Z6156,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z347 4),Z3830,Z7474,(R u4 Z347 4)⟩,⟨Z1235,(R Z4896 u78 78),Z1235,Z1235⟩,⟨Z2196,Z5691,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z6438,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4238 u56 56) u87 87) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,(R Z5186 u127 127),Z1510,Z1510⟩,⟨Z2351,(R (R Z5778 u106 106) u127 127),Z2351,Z2351⟩,⟨Z3093,Z6734,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4606 u56 56) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1816,(R (R Z5386 u56 56) u120 120),Z1816,Z1816⟩,⟨(R u64 Z2468 64),(R (R Z5863 u56 56) u120 120),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3418,Z6928,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3689,Z7287,(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2025,(R Z5552 u93 93),Z2025,Z2025⟩,⟨(R u53 Z2728 53),Z6234,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3877,Z7542,(R u1 Z392 1)⟩,⟨Z1305,Z5086,Z1305,Z1305⟩,⟨Z2238,(R (R (R Z5713 u56 56) u106 106) u120 120),Z2238,Z2238⟩,⟨(R u121 Z2941 121),Z6514,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4346 u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1643 96),(R Z5266 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2367,(R (R Z5798 u56 56) u120 120),Z2367,Z2367⟩,⟨(R u64 Z3174 64),Z6767,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z811,(R (R Z4657 u56 56) u120 120),Z811,Z811⟩,⟨(R u68 Z1853 68),(R (R Z5413 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,Z5978,Z2498,Z2498⟩,⟨Z3471,Z7043,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7056,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z4676,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R Z5425 u91 91) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2505 u128 128),Z5992,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3708,Z7301,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R Z4843 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R Z5559 u93 93),Z2030,Z2030⟩,⟨(R u53 Z2736 53),Z6253,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,Z7619,(R u65 Z418 65)⟩,⟨Z1314,(R Z5093 u91 91),Z1314,Z1314⟩,⟨Z2243,Z5719,Z2243,Z2243⟩,⟨Z2946,Z6542,Z2946,Z2946⟩⟩,⟨⟨Z654,(R Z4364 u91 91),Z654,Z654⟩,⟨Z1659,(R Z5283 u87 87),Z1659,Z1659⟩,⟨Z2388,(R Z5806 u127 127),Z2388,Z2388⟩,⟨(R Z3206 u128 128),Z6775,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7078,(R u65 Z28 65)⟩,⟨Z895,(R (R Z4715 u56 56) u120 120),Z895,Z895⟩,⟨(R u117 Z1911 117),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2601,Z6054,Z2601,Z2601⟩⟩,⟨⟨Z248,Z3739,Z7398,Z248⟩,⟨Z1110,(R (R Z4862 u78 78) u106 106),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R (R Z5586 u93 93) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2759 53),Z6312,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z466,(R (R Z4012 u78 78) u106 106),Z7719,Z466⟩,⟨(R Z1364 u31 31),Z5133,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2285,Z5741,Z2285,Z2285⟩,⟨(R u121 Z2981 121),Z6646,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,(R (R Z4498 u56 56) u120 120),Z670,Z670⟩,⟨Z1735,(R Z5325 u91 91),Z1735,Z1735⟩,⟨Z2418,(R (R Z5828 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3325,Z6814,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z7129,(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R Z4761 u78 78),Z941,Z941⟩,⟨Z1959,(R Z5501 u91 91),Z1959,Z1959⟩,⟨Z2663,Z6125,Z2663,Z2663⟩⟩,⟨⟨(R Z306 u15 15),Z3787,Z7440,(R Z306 u15 15)⟩,⟨(R Z1155 u31 31),(R (R (R Z4879 u56 56) u78 78) u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2149,Z5672,Z2149,Z2149⟩,⟨(R u53 Z2820 53),Z6382,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4133 u93 93),Z7813,(R u4 Z548 4)⟩,⟨(R Z1469 u31 31),(R Z5164 u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2325,(R Z5761 u106 106),Z2325,Z2325⟩,⟨(R u64 Z3057 64),Z6713,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R (R Z4573 u56 56) u106 106) u120 120),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1789,Z5365,Z1789,Z1789⟩,⟨(R u64 Z2457 64),(R (R (R Z5849 u56 56) u120 120) u127 127),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,Z7181,(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R (R Z4804 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z5533 u93 93),Z1984,Z1984⟩,⟨(R Z2713 u120 120),Z6178,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3840,Z7483,(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z4901 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,(R (R Z5698 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z6466,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4273 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1537 96),(R Z5192 u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2356,(R (R (R Z5784 u56 56) u106 106) u120 120),Z2356,Z2356⟩,⟨(R Z3101 u128 128),Z6740,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4616,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1827 4),(R Z5396 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2473 64),(R Z5868 u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3427,Z6949,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7063,(R u1 Z14 1)⟩,⟨Z869,(R (R Z4680 u56 56) u120 120),Z869,Z869⟩,⟨(R u53 Z1874 53),(R Z5443 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6009,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3718,Z7305,(R u65 Z206 65)⟩,⟨Z1076,(R Z4847 u78 78),Z1076,Z1076⟩,⟨(R Z2053 u56 56),(R Z5566 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2741 117),Z6270,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z7641,(R u65 Z427 65)⟩,⟨Z1328,(R (R Z5101 u91 91) u127 127),Z1328,Z1328⟩,⟨Z2248,Z5723,Z2248,Z2248⟩,⟨(R u57 Z2950 57),Z6554,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z658,(R Z4397 u93 93),Z658,Z658⟩,⟨(R u65 Z1692 65),(R (R Z5291 u87 87) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5811 u56 56) u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3217 64),Z6781,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7087,(R u65 Z32 65)⟩,⟨Z903,(R (R (R Z4719 u56 56) u120 120) u127 127),Z903,Z903⟩,⟨Z1924,(R Z5479 u91 91),Z1924,Z1924⟩,⟨Z2610,Z6074,Z2610,Z2610⟩⟩,⟨⟨Z254,Z3754,Z7404,Z254⟩,⟨Z1116,(R (R Z4866 u78 78) u106 106),Z1116,Z1116⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u53 Z2763 53),Z6330,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4018 u78 78),Z7730,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),(R Z5138 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2291 u106 106),(R (R Z5748 u56 56) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),Z6661,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z676,(R (R Z4537 u56 56) u120 120),Z676,Z676⟩,⟨Z1750,(R Z5332 u93 93),Z1750,Z1750⟩,⟨(R u79 Z2431 79),(R (R Z5833 u56 56) u120 120),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3337,Z6826,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,Z7134,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z966 u87 87),(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1965,(R Z5506 u91 91),Z1965,Z1965⟩,⟨Z2669,Z6132,Z2669,Z2669⟩⟩,⟨⟨Z334,Z3799,Z7448,Z334⟩,⟨(R Z1203 u32 32),(R Z4887 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2158,Z5680,Z2158,Z2158⟩,⟨(R (R (R Z2857 u87 87) u120 120) u127 127),Z6406,(R (R (R Z2857 u87 87) u120 120) u127 127),(R (R (R Z2857 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z557 4),Z4157,Z7843,(R u4 Z557 4)⟩,⟨(R Z1473 u31 31),(R Z5171 u127 127),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2344,(R (R Z5767 u106 106) u127 127),Z2344,Z2344⟩,⟨(R u64 Z3071 64),Z6721,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4589,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1802,(R Z5374 u106 106),Z1802,Z1802⟩,⟨Z2461,Z5854,Z2461,Z2461⟩,⟨Z3386,Z6896,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3652,Z7192,(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,(R (R Z5544 u93 93) u106 106),Z1998,Z1998⟩,⟨(R Z2717 u120 120),Z6202,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,Z7509,(R u68 Z373 68)⟩,⟨Z1288,(R (R (R Z5069 u56 56) u87 87) u120 120),Z1288,Z1288⟩,⟨Z2220,(R (R (R Z5704 u56 56) u120 120) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z6482,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4290,Z595,Z595⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R (R (R Z5218 u56 56) u87 87) u91 91) u120 120),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2360,(R (R Z5788 u106 106) u127 127),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6745,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4634 u56 56) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R (R Z5404 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2484,Z5923,Z2484,Z2484⟩,⟨Z3445,Z6989,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7069,(R u1 Z18 1)⟩,⟨Z877,(R (R Z4696 u56 56) u120 120),Z877,Z877⟩,⟨(R u53 Z1885 53),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6018,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3726,Z7349,(R u65 Z218 65)⟩,⟨Z1090,(R Z4851 u78 78),Z1090,Z1090⟩,⟨Z2058,(R (R (R Z5573 u56 56) u93 93) u120 120),Z2058,Z2058⟩,⟨(R u117 Z2745 117),Z6282,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,(R (R Z3984 u78 78) u87 87),Z7665,Z436⟩,⟨Z1335,(R Z5108 u93 93),Z1335,Z1335⟩,⟨Z2264,(R (R Z5728 u56 56) u120 120),Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z662,(R (R (R Z4408 u56 56) u93 93) u120 120),Z662,Z662⟩,⟨Z1706,(R (R (R Z5307 u56 56) u87 87) u120 120),Z1706,Z1706⟩,⟨Z2403,(R Z5816 u127 127),Z2403,Z2403⟩,⟨(R u64 Z3267 64),Z6787,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7108,(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R Z4752 u78 78),Z913,Z913⟩,⟨Z1939,(R Z5488 u91 91),Z1939,Z1939⟩,⟨Z2634,Z6090,Z2634,Z2634⟩⟩,⟨⟨(R Z275 u78 78),Z3775,Z7424,(R Z275 u78 78)⟩,⟨Z1123,(R Z4870 u78 78),Z1123,Z1123⟩,⟨(R u57 Z2093 57),(R Z5664 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2787 117),Z6342,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4033 u56 56) u78 78) u120 120),Z7755,(R Z515 u15 15)⟩,⟨(R u96 Z1431 96),(R Z5149 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,(R Z5753 u106 106),Z2295,Z2295⟩,⟨(R u57 Z3012 57),Z6674,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4548,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1763 u106 106),(R Z5353 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2438,(R Z5837 u127 127),Z2438,Z2438⟩,⟨Z3352,Z6843,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3620,Z7149,(R u4 Z148 4)⟩,⟨Z970,(R Z4788 u78 78),Z970,Z970⟩,⟨Z1971,(R (R Z5522 u93 93) u106 106),Z1971,Z1971⟩,⟨(R Z2691 u56 56),Z6149,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z341 4),Z3808,Z7461,(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R Z4892 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2162,(R Z5686 u127 127),Z2162,Z2162⟩,⟨(R u57 Z2918 57),Z6426,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4174 u56 56) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5179 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2348,(R (R Z5773 u106 106) u127 127),Z2348,Z2348⟩,⟨Z3087,Z6731,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z749 79),Z4600,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R Z5379 u106 106),Z1813,Z1813⟩,⟨Z2465,(R (R Z5858 u56 56) u120 120),Z2465,Z2465⟩,⟨Z3413,Z6910,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,Z7253,(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R (R Z4818 u78 78) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,(R (R Z5549 u93 93) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2723 53),Z6218,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z384,Z3874,Z7520,Z384⟩,⟨Z1299,Z5080,Z1299,Z1299⟩,⟨Z2225,(R Z5708 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z6502,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z607,Z4301,Z607,Z607⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5256 u87 87),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2364,Z5793,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6760,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4644,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1839,Z5410,Z1839,Z1839⟩,⟨Z2491,Z5966,Z2491,Z2491⟩,⟨Z3456,Z7031,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z7074,(R u65 Z24 65)⟩,⟨Z887,(R Z4707 u127 127),Z887,Z887⟩,⟨(R u117 Z1903 117),(R (R (R Z5460 u56 56) u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2576,Z6038,Z2576,Z2576⟩⟩,⟨⟨Z236,Z3733,Z7359,Z236⟩,⟨Z1100,(R (R Z4858 u78 78) u127 127),Z1100,Z1100⟩,⟨Z2067,(R (R (R Z5582 u56 56) u93 93) u120 120),Z2067,Z2067⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z459,(R (R Z3993 u78 78) u93 93),Z7693,Z459⟩,⟨Z1339,Z5127,Z1339,Z1339⟩,⟨Z2274,Z5732,Z2274,Z2274⟩,⟨(R u121 Z2974 121),Z6630,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4481,Z666,Z666⟩,⟨Z1723,(R (R Z5312 u87 87) u127 127),Z1723,Z1723⟩,⟨Z2409,(R Z5822 u127 127),Z2409,Z2409⟩,⟨Z3317,Z6791,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,Z7118,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R Z4757 u78 78),Z917,Z917⟩,⟨Z1948,(R (R (R Z5495 u56 56) u91 91) u120 120),Z1948,Z1948⟩,⟨Z2649,Z6110,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3782,Z7431,Z281⟩,⟨Z1127,(R (R Z4875 u78 78) u127 127),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6362,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z526 79),(R Z4040 u78 78),Z7763,(R u79 Z526 79)⟩,⟨Z1436,Z5158,Z1436,Z1436⟩,⟨Z2318,(R (R (R Z5757 u56 56) u106 106) u120 120),Z2318,Z2318⟩,⟨(R u121 Z3027 121),Z6682,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4560 u106 106),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z1776,(R (R Z5359 u56 56) u120 120),Z1776,Z1776⟩,⟨(R Z2448 u127 127),(R (R Z5843 u56 56) u120 120),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,Z7164,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z4793 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R Z5526 u93 93),Z1975,Z1975⟩,⟨Z2700,Z6158,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z351 4),Z3833,Z7475,(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z4897 u78 78) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5692 u127 127),Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6442,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4248 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1517,(R (R Z5187 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2352,(R (R (R Z5779 u56 56) u106 106) u120 120),Z2352,Z2352⟩,⟨Z3094,Z6735,Z3094,Z3094⟩⟩,⟨⟨Z758,(R (R Z4608 u56 56) u120 120),Z758,Z758⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨Z2469,(R (R Z5864 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3420,Z6934,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3691,Z7294,(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,(R Z5553 u93 93),Z2026,Z2026⟩,⟨(R u53 Z2729 53),Z6238,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3878,Z7567,(R u1 Z395 1)⟩,⟨Z1310,(R Z5087 u127 127),Z1310,Z1310⟩,⟨Z2239,(R Z5715 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z6518,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4350 u91 91),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1644 96),(R (R Z5267 u87 87) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2368,Z5802,Z2368,Z2368⟩,⟨Z3183,Z6768,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4659 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R (R (R Z5414 u56 56) u120 120) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2501 u128 128),Z5982,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3472,Z7046,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7057,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z4677 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5427 u56 56) u91 91) u93 93) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2506 u128 128),Z5998,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3710,Z7302,(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z4844 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,(R (R (R Z5562 u56 56) u93 93) u120 120),Z2031,Z2031⟩,⟨(R u117 Z2737 117),Z6254,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,Z7627,(R u65 Z421 65)⟩,⟨Z1319,(R Z5094 u91 91),Z1319,Z1319⟩,⟨Z2244,Z5720,Z2244,Z2244⟩,⟨(R u57 Z2947 57),Z6546,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z655,(R Z4373 u93 93),Z655,Z655⟩,⟨(R u1 Z1663 1),(R Z5285 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5807 u56 56) u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z6776,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z7079,(R u65 Z29 65)⟩,⟨Z897,(R (R Z4716 u56 56) u120 120),Z897,Z897⟩,⟨(R u117 Z1913 117),(R Z5476 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2602,Z6058,Z2602,Z2602⟩⟩,⟨⟨Z249,Z3741,Z7399,Z249⟩,⟨Z1113,(R (R Z4863 u78 78) u106 106),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z5653 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2760 53),Z6318,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4013 u78 78),Z7723,(R Z487 u78 78)⟩,⟨(R Z1367 u31 31),(R (R Z5134 u56 56) u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2287,(R (R Z5743 u56 56) u120 120),Z2287,Z2287⟩,⟨Z2999,Z6653,Z2999,Z2999⟩⟩,⟨⟨Z671,Z4501,Z671,Z671⟩,⟨Z1736,(R (R Z5326 u91 91) u127 127),Z1736,Z1736⟩,⟨(R Z2423 u15 15),Z5830,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3327,Z6819,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,Z7131,(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,(R (R (R Z4764 u56 56) u78 78) u120 120),Z942,Z942⟩,⟨Z1961,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1961,Z1961⟩,⟨Z2665,Z6126,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z316 79),Z3789,Z7442,(R u79 Z316 79)⟩,⟨Z1182,(R Z4881 u78 78),Z1182,Z1182⟩,⟨Z2151,Z5675,Z2151,Z2151⟩,⟨(R u53 Z2821 53),Z6386,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4134 u93 93),Z7827,(R u4 Z551 4)⟩,⟨(R Z1470 u31 31),(R (R Z5168 u56 56) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2328,(R Z5762 u106 106),Z2328,Z2328⟩,⟨Z3062,Z6716,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4574 u56 56) u106 106) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1792,(R (R Z5369 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2458,(R Z5851 u127 127),Z2458,Z2458⟩,⟨Z3382,Z6879,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7184,(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R (R Z4808 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1985,(R (R (R Z5538 u56 56) u93 93) u120 120),Z1985,Z1985⟩,⟨(R Z2714 u120 120),Z6182,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,Z7484,(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R Z4902 u78 78) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z5700,Z2213,Z2213⟩,⟨(R u121 Z2931 121),Z6470,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4281,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),(R Z5202 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2357,(R (R (R (R Z5785 u56 56) u106 106) u120 120) u127 127),Z2357,Z2357⟩,⟨Z3102,Z6742,Z3102,Z3102⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4624,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z5399 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2474 64),(R (R Z5869 u56 56) u120 120),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3428,Z6951,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7064,(R u1 Z15 1)⟩,⟨Z871,Z4681,Z871,Z871⟩,⟨(R u53 Z1877 53),(R (R Z5444 u91 91) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6010,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3719,Z7310,(R u65 Z207 65)⟩,⟨Z1082,(R (R Z4848 u78 78) u127 127),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R (R (R Z5568 u56 56) u93 93) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3887,Z7648,(R u65 Z428 65)⟩,⟨Z1330,(R Z5103 u93 93),Z1330,Z1330⟩,⟨Z2254,(R Z5724 u127 127),Z2254,Z2254⟩,⟨(R u57 Z2951 57),Z6562,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z659,(R (R (R Z4405 u56 56) u93 93) u120 120),Z659,Z659⟩,⟨(R u65 Z1694 65),(R (R (R Z5294 u56 56) u87 87) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5812 u56 56) u120 120),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3219 64),Z6782,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,Z7092,(R u65 Z33 65)⟩,⟨Z905,(R (R (R Z4720 u56 56) u120 120) u127 127),Z905,Z905⟩,⟨Z1931,(R Z5481 u91 91),Z1931,Z1931⟩,⟨Z2611,Z6078,Z2611,Z2611⟩⟩,⟨⟨Z258,Z3756,Z7411,Z258⟩,⟨Z1119,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5659 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2784 117),Z6334,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4024 u78 78),Z7744,(R (R Z492 u78 78) u106 106)⟩,⟨Z1418,Z5140,Z1418,Z1418⟩,⟨(R Z2292 u106 106),(R (R (R Z5749 u56 56) u120 120) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3003 57),Z6662,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z677,(R (R Z4538 u56 56) u120 120),Z677,Z677⟩,⟨(R Z1760 u106 106),(R Z5333 u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2432,(R (R (R Z5834 u56 56) u120 120) u127 127),Z2432,Z2432⟩,⟨Z3339,Z6829,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z7135,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4784 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,(R (R Z5507 u91 91) u127 127),Z1966,Z1966⟩,⟨Z2670,Z6138,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z335 4),Z3801,Z7449,(R u4 Z335 4)⟩,⟨(R Z1205 u56 56),(R (R Z4888 u78 78) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2159,Z5681,Z2159,Z2159⟩,⟨(R u57 Z2914 57),Z6410,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4158,Z7846,(R u4 Z560 4)⟩,⟨Z1500,(R (R Z5174 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2345,(R Z5768 u106 106),Z2345,Z2345⟩,⟨Z3072,Z6723,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z746 79),Z4593,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1803,(R Z5375 u106 106),Z1803,Z1803⟩,⟨(R u64 Z2462 64),Z5855,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3665,Z7198,(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R (R Z4814 u78 78) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2004,(R (R Z5545 u93 93) u106 106),Z2004,Z2004⟩,⟨(R Z2718 u120 120),Z6206,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3866,Z7510,(R u68 Z377 68)⟩,⟨Z1293,(R Z5071 u87 87),Z1293,Z1293⟩,⟨Z2222,Z5705,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6486,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5220 u87 87) u91 91),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2361,Z5789,Z2361,Z2361⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6746,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4635 u56 56) u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1836 4),Z5406,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2485,Z5954,Z2485,Z2485⟩,⟨Z3446,Z6997,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,Z7070,(R u65 Z20 65)⟩,⟨Z879,Z4704,Z879,Z879⟩,⟨(R u53 Z1888 53),(R Z5451 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6022,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3727,Z7350,(R u65 Z219 65)⟩,⟨Z1093,(R Z4853 u78 78),Z1093,Z1093⟩,⟨Z2060,(R (R Z5576 u93 93) u127 127),Z2060,Z2060⟩,⟨(R u117 Z2747 117),Z6286,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R Z3985 u78 78),Z7674,Z440⟩,⟨Z1336,(R (R (R Z5111 u56 56) u93 93) u120 120),Z1336,Z1336⟩,⟨Z2267,Z5729,Z2267,Z2267⟩,⟨(R u57 Z2955 57),Z6614,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z663,(R Z4409 u93 93),Z663,Z663⟩,⟨Z1712,(R (R (R Z5308 u56 56) u87 87) u120 120),Z1712,Z1712⟩,⟨Z2404,Z5817,Z2404,Z2404⟩,⟨(R u64 Z3270 64),Z6788,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,Z7114,(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,(R (R Z4753 u78 78) u91 91),Z914,Z914⟩,⟨Z1942,(R (R (R Z5490 u56 56) u91 91) u120 120),Z1942,Z1942⟩,⟨Z2635,Z6094,Z2635,Z2635⟩⟩,⟨⟨(R Z276 u78 78),Z3776,Z7427,(R Z276 u78 78)⟩,⟨Z1124,(R Z4871 u78 78),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5665 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2788 117),Z6350,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z517,(R (R (R Z4034 u56 56) u78 78) u120 120),Z7756,Z517⟩,⟨(R u96 Z1432 96),(R (R (R Z5153 u56 56) u106 106) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2299,(R Z5754 u106 106),Z2299,Z2299⟩,⟨(R u57 Z3013 57),Z6677,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4552 u127 127),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R Z1764 u106 106),Z5355,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u79 Z2440 79),Z5838,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3353,Z6844,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3621,Z7159,(R u4 Z149 4)⟩,⟨(R u4 Z973 4),(R (R Z4789 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z5523 u93 93),Z1972,Z1972⟩,⟨(R Z2692 u56 56),Z6150,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z345 4),Z3809,Z7462,(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R (R Z4893 u78 78) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,Z5687,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6430,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4177,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,(R (R Z5183 u56 56) u120 120),Z1508,Z1508⟩,⟨Z2349,(R (R (R Z5775 u56 56) u106 106) u120 120),Z2349,Z2349⟩,⟨Z3088,Z6732,Z3088,Z3088⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z4604,(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1814,(R Z5380 u106 106),Z1814,Z1814⟩,⟨(R u64 Z2466 64),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3415,Z6917,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,Z7265,(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R (R Z4819 u78 78) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2012,Z2012⟩,⟨(R u53 Z2724 53),Z6222,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3875,Z7527,Z387⟩,⟨Z1300,Z5081,Z1300,Z1300⟩,⟨Z2236,(R Z5709 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z6506,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z609,Z4308,Z609,Z609⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5260 u87 87),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2365,Z5794,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6764,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4652,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1848 68),(R Z5411 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2493,Z5970,Z2493,Z2493⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7075,(R u65 Z25 65)⟩,⟨Z888,(R Z4708 u127 127),Z888,Z888⟩,⟨(R u117 Z1905 117),(R Z5462 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2581,Z6042,Z2581,Z2581⟩⟩,⟨⟨Z237,Z3735,Z7360,Z237⟩,⟨Z1101,(R (R Z4859 u78 78) u106 106),Z1101,Z1101⟩,⟨Z2071,(R (R (R (R Z5583 u56 56) u93 93) u120 120) u127 127),Z2071,Z2071⟩,⟨(R u117 Z2752 117),Z6306,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z461,(R Z4001 u78 78),Z7695,Z461⟩,⟨Z1340,(R Z5128 u106 106),Z1340,Z1340⟩,⟨Z2275,Z5736,Z2275,Z2275⟩,⟨(R u121 Z2976 121),Z6634,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z667,Z4485,Z667,Z667⟩,⟨Z1726,(R (R Z5313 u91 91) u93 93),Z1726,Z1726⟩,⟨Z2412,Z5823,Z2412,Z2412⟩,⟨Z3319,Z6796,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,Z7123,(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R (R Z4758 u78 78) u106 106),Z935,Z935⟩,⟨Z1949,(R Z5496 u91 91),Z1949,Z1949⟩,⟨Z2658,Z6114,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3783,Z7434,Z291⟩,⟨Z1128,(R Z4876 u78 78),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z5669 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),Z6370,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4044 u78 78),Z7764,(R u79 Z532 79)⟩,⟨(R u96 Z1438 96),(R (R Z5161 u56 56) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2319,(R Z5758 u106 106),Z2319,Z2319⟩,⟨(R u121 Z3028 121),Z6690,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4562 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1782,(R Z5362 u127 127),Z1782,Z1782⟩,⟨Z2454,(R Z5846 u127 127),Z2454,Z2454⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3639,Z7167,(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R Z4794 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R (R (R Z5528 u56 56) u93 93) u120 120),Z1976,Z1976⟩,⟨Z2701,Z6162,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z352 4),Z3835,Z7476,(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4898 u56 56) u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,(R (R Z5694 u56 56) u120 120),Z2202,Z2202⟩,⟨(R u57 Z2927 57),Z6450,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4254 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z5188 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2353,(R Z5781 u106 106),Z2353,Z2353⟩,⟨Z3098,Z6736,Z3098,Z3098⟩⟩,⟨⟨Z771,Z4609,Z771,Z771⟩,⟨Z1818,Z5391,Z1818,Z1818⟩,⟨(R u64 Z2470 64),(R (R (R Z5865 u56 56) u120 120) u127 127),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3692,Z7295,(R u68 Z173 68)⟩,⟨Z1018,(R Z4840 u78 78),Z1018,Z1018⟩,⟨Z2027,(R (R (R Z5555 u56 56) u93 93) u120 120),Z2027,Z2027⟩,⟨(R u53 Z2731 53),Z6242,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3879,Z7576,(R u1 Z396 1)⟩,⟨Z1311,(R (R Z5088 u91 91) u93 93),Z1311,Z1311⟩,⟨Z2240,(R (R Z5716 u106 106) u127 127),Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z6522,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4352 u91 91),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1646 96),(R (R (R (R Z5273 u56 56) u87 87) u106 106) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2376,(R (R Z5803 u56 56) u120 120),Z2376,Z2376⟩,⟨Z3203,Z6769,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4660 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1857 68),(R Z5416 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2502,Z5986,Z2502,Z2502⟩,⟨Z3488,Z7049,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32189 ok32189)
