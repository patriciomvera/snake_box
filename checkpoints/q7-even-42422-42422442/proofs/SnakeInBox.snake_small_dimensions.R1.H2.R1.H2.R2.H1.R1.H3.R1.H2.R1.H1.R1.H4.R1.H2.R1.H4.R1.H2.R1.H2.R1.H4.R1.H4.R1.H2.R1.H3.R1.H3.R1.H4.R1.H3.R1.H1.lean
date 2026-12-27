import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s37633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513899808129212) (lf 1062952873400696880) (lf 57349)) (node (lf 1035923583015338118) (lf 9664102416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 1004393987374891044) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 7010501416418004992014) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 3162383) (lf 8560226102284798001212) (lf 9731907717)) (node (lf 129754989961380) (lf 113254932578332) (lf 129754989961380) (lf 129754989961380)) (node (lf 8191291231262545068174) (lf 1153052361456877678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1062930883168043028) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 11677368366) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 8707718961494147710984) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 1098968476816900132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3959676955) (lf 3506557) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1071950177184858124) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 8560172046994641551398) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597575) (lf 140204578824383) (lf 1044949469739221040) (lf 1597575)) (node (lf 58827831894059) (lf 8855337954478412857360) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769480) (lf 950362886608748582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1152999578522746894) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820593553129611) (lf 3309861) (lf 8707746012778725933118) (lf 909820593553129611)) (node (lf 61027123585067) (lf 16912449564) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843418185) (lf 6051171642093026263048) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 9002857866071852417044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473609) (lf 3539285) (lf 3288473609) (lf 3288473609)) (node (lf 34638710399027) (lf 1008908577555300404) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 846754799297871884) (lf 1777875) (lf 1777875)) (node (lf 111225898279995991999184976) (lf 9445579732637779984420) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86441664369572064459407374) (lf 286744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015844126878) (lf 8855365009061525962828) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832804045) (lf 1062947375842476044) (lf 14832804045) (lf 14832804045)) (node (lf 1153056760913527000) (lf 936842186350526506) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 10000343173) (lf 17249067261) (lf 7231970451485188653106) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1135002771930857496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344237589254090412032012) (lf 116011093688368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 9002947934765865107470) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3260721) (lf 8781695128555888640080) (lf 1171471)) (node (lf 1071961176664260774) (lf 1144030862041055260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353743) (lf 7674584199774221926408) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 9003074038853966594068) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 16107044918) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 747687700647411724) (lf 5973385289) (lf 5973385289)) (node (lf 1153054011597586640) (lf 9003074047650059616292) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6509797401) (lf 14228676692) (lf 6509797401) (lf 6509797401)) (node (lf 125907840344261) (lf 1004417075240370184) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 1153025966801928204) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 16846250171) (lf 9002857878166480322602) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 9003056040948131495986) (lf 11208351879)) (node (lf 59927477755949) (lf 927828389891653660) (lf 59927477755949) (lf 59927477755949)) (node (lf 1062970472298815684) (lf 1044951124644003900) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175145161) (lf 6936723450620822208532) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938927759) (lf 3522875) (lf 96217938927759) (lf 96217938927759)) (node (lf 30240126951443) (lf 123155906297886) (lf 30240126951443) (lf 30240126951443)) (node (lf 8855446076609906966672) (lf 1062924286098276360) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485231) (lf 6936741473815424745508) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 131954818023496) (lf 33539064438813) (lf 33539064438813)) (node (lf 614427) (lf 846767993437601804) (lf 614427) (lf 614427)) (node (lf 13724904574675183108148) (lf 1098969576328527910) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10773348923200854310916) (lf 783705503086903312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 122608700391436) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 1071986461069115404) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 9003074050948594499626) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 548871) (lf 70927023792239) (lf 936853181466918960) (lf 548871)) (node (lf 1368201) (lf 102264245534736) (lf 1368201) (lf 1368201)) (node (lf 128107132035269) (lf 1004400584444756004) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 9445471634152094990350) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3408153) (lf 9445669817824467091516) (lf 900799099506311300)) (node (lf 26941189349391) (lf 113254932594716) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 765686706262343688) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 6936777493816350752788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 3457357) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299797) (lf 112161863598126) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 8781587002582412951560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084202577) (lf 7674647265562168016932) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 34638576082975) (lf 139653010145376) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 103358119936012) (lf 6510321741) (lf 6510321741)) (node (lf 17249001705) (lf 9002947947960004640806) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 1153035862406725680) (lf 1597587)) (node (lf 102816082665643) (lf 9298077826646756917264) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 116009885630506) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 7010609502809062080526) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674763) (lf 3227943) (lf 9003074061943710777406) (lf 42334217674763)) (node (lf 61026049777679) (lf 954873077803057180) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 9445372551661757775880) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091597) (lf 9445588731040941719572) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731948680) (lf 3490135) (lf 9731948680) (lf 9731948680)) (node (lf 94902964506261946789871642) (lf 14227767348) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777815) (lf 1152999578522468364) (lf 1777815) (lf 1777815)) (node (lf 141303419363565) (lf 7674728330355460833316) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999886538786652302) (lf 1335324) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019321196232862) (lf 8855446074954330406990) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 794719) (lf 855787287454646284) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 1098971775351783466) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221666949) (lf 17249067233) (lf 9002857882564526833714) (lf 13221666949)) (node (lf 26941055131661) (lf 12482723864) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 107758515421232) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551800392) (lf 9445804900524521013262) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 43433863553039) (lf 3375413) (lf 9445804936808404729936) (lf 43433863553039)) (node (lf 26941189365777) (lf 1135039055815114780) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178579145) (lf 7674593206973476683784) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 9445831925420820168724) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15944596496403) (lf 3178857) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 112162668904506) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 846766893925957644) (lf 5973286937) (lf 5973286937)) (node (lf 16577896691) (lf 765703199339659302) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 122606552645644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564909264) (lf 1071964470836232204) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889558125) (lf 8560172049193664806954) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9445831941913494585394) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 927836086473162780) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 1153024867290472508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 8781397857995132813332) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 3162431) (lf 113810124955787) (lf 113810124955787)) (node (lf 92484965266054652776169490) (lf 11543150636) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 6936777487219280986120) (lf 679955) (lf 679955)) (node (lf 131407143362735) (lf 8707628904894762926116) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3691175943) (lf 3506545) (lf 3691175943) (lf 3691175943)) (node (lf 68723570810925) (lf 116561923440716) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810643) (lf 1044926379994693644) (lf 1810643) (lf 1810643)) (node (lf 16443662549) (lf 8560090982201348735014) (lf 16443662549) (lf 16443662549))) (node (node (lf 15369347237) (lf 9663905808) (lf 15369347237) (lf 15369347237)) (node (lf 15503777927) (lf 140751649374220) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1153052355081388044) (lf 1892515) (lf 1892515)) (node (lf 141304224719069) (lf 846774590507466800) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 115457138711704186097745982) (lf 1098982770468175920) (lf 1106053)) (node (lf 1908901) (lf 116557896908816) (lf 1908901) (lf 1908901)) (node (lf 128106595131529) (lf 950373881590972452) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 801718802353356814) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3490077) (lf 9445777904215524180028) (lf 2885787659)) (node (lf 61026184060967) (lf 927843783054671900) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 855758700151930888) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016382146554406048989228) (lf 9002812830075578630164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473615) (lf 3440975) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950764670996) (lf 131953073193006) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 729159) (lf 9003056017858387312648) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 9445534696641506197540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537051025421) (lf 3178881) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 7600977402648716738632) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369941) (lf 127550328537100) (lf 8389369941) (lf 8389369941)) (node (lf 2105589) (lf 9445777892120896274470) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 70927023841393) (lf 1153049056546455600) (lf 2483101701)) (node (lf 129205167038635) (lf 3489890328) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 1004406082405629994) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 8707709957593427836942) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3195179) (lf 8781587035567761784900) (lf 42333143932933)) (node (lf 105015105904783) (lf 1080976068271767580) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 8707529810309797806088) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 8560226080294565445652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13959831688) (lf 3490139) (lf 13959831688) (lf 13959831688)) (node (lf 105016045559987) (lf 17046683700) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827015) (lf 81367081844748) (lf 1827015) (lf 1827015)) (node (lf 141303419347177) (lf 8560226089090658467876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140077751713934) (lf 918828892922937388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 122604673400840) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1062952873400696844) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 8707664936990316838954) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1006706695) (lf 141304224686305) (lf 9002866889763781591090) (lf 1006706695)) (node (lf 59926403964965) (lf 14227767320) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 140752454680624) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 6936714443421567451156) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723245044590043146) (lf 3359031) (lf 9445795942803289505896) (lf 81605370723245044590043146)) (node (lf 1369121227842879504) (lf 95668115193886) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 132505178579089) (lf 7674611221371986198536) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090799) (lf 7010510435711887654948) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 3342697) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 131953878499386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 1044925280483049484) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 8707628905994274553894) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 122606955347980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 1062963868517138444) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419804) (lf 8781587021274110623786) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9739988966106397196292) (lf 3227913) (lf 8781505966376422457404) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 918829986595848220) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 1044957721847988286) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 7674611227969055965204) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697607) (lf 3195205) (lf 113811198697607) (lf 113811198697607)) (node (lf 133053390676130) (lf 113261241024556) (lf 133053390676130) (lf 133053390676130)) (node (lf 1728659) (lf 7231970428395444469768) (lf 1728659) (lf 1728659)) (node (lf 8855513644349823500462) (lf 801730896981262372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910025) (lf 3449251) (lf 1677910025) (lf 1677910025)) (node (lf 11658900734477227950124) (lf 139651667968076) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1827019) (lf 1153012772662198284) (lf 1827019) (lf 1827019)) (node (lf 16443547861) (lf 7231970444888118886438) (lf 16443547861) (lf 16443547861))) (node (node (lf 30239724199943) (lf 1008885487810871312) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 950352989795991572) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 7674512145478718750734) (lf 1990851) (lf 1990851)) (node (lf 141304224522429) (lf 1062947375842476080) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1597573) (lf 141304358985919) (lf 1062957271447273520) (lf 1597573)) (node (lf 1400875) (lf 139647641436176) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1071972720797663268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 936826793187737614) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3178789) (lf 9003083068043453907004) (lf 11476787339)) (node (lf 34637770743847) (lf 13825064988) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192783) (lf 1062924286097981448) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 7674692292762348781588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578662) (lf 8855392014166615818286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974919) (lf 9445804897225986129928) (lf 974919) (lf 974919)) (node (lf 70926084153425) (lf 8560136017098110894116) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 33537050976269) (lf 9663963152) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911243935) (lf 8855365006862502707272) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389369885) (lf 140746078683148) (lf 8389369885) (lf 8389369885)) (node (lf 17248887001) (lf 801734195516145706) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4630618117) (lf 1729453183866994800) (lf 1099009158747635760) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 131948911755288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1044951123436044330) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 8781505941087655018510) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 9003074065242245660740) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 1135020364117164060) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858316945) (lf 738665108900970504) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167084) (lf 9445669795834234535956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 13690830902) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 1044916484389896204) (lf 2023575) (lf 2023575)) (node (lf 1153054011731837160) (lf 8781695104366632828964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080579601) (lf 13423370312) (lf 2080579601) (lf 2080579601)) (node (lf 97926681079912863791333380) (lf 122604673695752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 882809985133166604) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 7674692304856976687146) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 9002947954557074407474) (lf 10134560903)) (node (lf 33538393350181) (lf 17046683672) (lf 33538393350181) (lf 33538393350181)) (node (lf 990906280989769924) (lf 950373882530496562) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175145189) (lf 8560027921910960783380) (lf 16175145189) (lf 16175145189))) (node (node (lf 113809185431691) (lf 3359035) (lf 9445831973799331790956) (lf 113809185431691)) (node (lf 1369155862660497424) (lf 109961766567966) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132506252353681) (lf 855758700152225800) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 8781397866791225835556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14228299922) (lf 3309933) (lf 14228299922) (lf 14228299922)) (node (lf 1548349) (lf 112163608428616) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1153011673150554124) (lf 1007709) (lf 1007709)) (node (lf 64329148440629) (lf 936839987327270950) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29140078338053) (lf 9663873040) (lf 29140078338053) (lf 29140078338053)) (node (lf 5302198343) (lf 122608163454988) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1062977062656868364) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 8781695107665167712298) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740205143287027277828) (lf 3195149) (lf 8560172059089269456956) (lf 9740205143287027277828)) (node (lf 1062952877763674276) (lf 1135002771930857500) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967695) (lf 1062977069569114216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 846758097833033748) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842263877932630150) (lf 3342661) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 138550008840236) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 8781496930589865377800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 936838887815643172) (lf 1974385) (lf 1974385))) (node (node (lf 2080612379) (lf 3391869) (lf 2080612379) (lf 2080612379)) (node (lf 12685099180) (lf 138552290541646) (lf 12685099180) (lf 12685099180)) (node (lf 2056403) (lf 855777391849848844) (lf 2056403) (lf 2056403)) (node (lf 7986798647) (lf 8781496947082539794470) (lf 7986798647) (lf 7986798647))) (node (node (lf 10847144912192639614982) (lf 86871082516496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1004406080929234964) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 855787287454646320) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 90117) (lf 9335178535360133824700) (lf 1071960072789655600) (lf 90117)) (node (lf 1368229) (lf 1008885487811067920) (lf 1368229) (lf 1368229)) (node (lf 110514274869385) (lf 950352990869733412) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 7231862345302922264590) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499205) (lf 3293455) (lf 8707800054874742849596) (lf 110510650499205)) (node (lf 1433647) (lf 123151745187868) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 639585914816921608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1071938082557001748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3375437) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 11677384750) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202601) (lf 1153011673150652452) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671579283) (lf 3539325) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 139652204838996) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 1098971775351734284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 9002893904764476096550) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204363) (lf 140204310388927) (lf 1062963868517138480) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 7600977371862391160848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 1004407181648838694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 6936777490517815869454) (lf 1892455) (lf 1892455))) (node (node (lf 42332338626571) (lf 3326245) (lf 9002947961154144174142) (lf 42332338626571)) (node (lf 61026049810447) (lf 17046683676) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 639585917098639368) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091621) (lf 9445579723841686962196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399019) (lf 13422362676) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 936826793187459084) (lf 1827033) (lf 1827033)) (node (lf 111225898279995991998988336) (lf 7674701308757696561188) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421577519247) (lf 1335320) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044462) (lf 8855446073854818779212) (lf 139650796044462) (lf 139650796044462)) (node (lf 16980353237) (lf 1071954575231434764) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 1044928579018031146) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 141304359002353) (lf 7674692309255023198258) (lf 11074084997)) (node (lf 1417261) (lf 426008) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 122608163455024) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551800420) (lf 9445669792535699652622) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 17043571204103) (lf 3309873) (lf 9003056057440805912656) (lf 17043571204103)) (node (lf 1071952929991475342) (lf 1080987063388209180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085573265) (lf 8781388844198808289288) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 9445795896623801139220) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3228003) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 16912449590) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 765702099425329164) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 9445795905419894161444) (lf 1990771) (lf 1990771))) (node (node (lf 6509797393) (lf 15033172003) (lf 6509797393) (lf 6509797393)) (node (lf 112713432342661) (lf 116008409006092) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 936856480001851404) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9372081034555501134010) (lf 9445579735936314867754) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 9445777898717966041138) (lf 13355835527)) (node (lf 59926672416781) (lf 1008893184392282140) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1062965523153518652) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 7674593213570546450452) (lf 1974505) (lf 1974505))) (node (node (lf 113810124972175) (lf 3178813) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225610018867) (lf 131951999451166) (lf 63225610018867) (lf 63225610018867)) (node (lf 8855446076609906933904) (lf 1071931485487235080) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 131407411798191) (lf 7231889378995314442276) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 3691192343) (lf 3408241) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 138551887888456) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 855775192826560524) (lf 1007643) (lf 1007643)) (node (lf 112434676543674628493180980) (lf 1153012772662280230) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10773348927598900822020) (lf 79168327090192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512007) (lf 127557509644300) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1099008059235991564) (lf 1925351) (lf 1925351)) (node (lf 139105067245757) (lf 9445795908718429044778) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 155659) (lf 70927023726655) (lf 1044939574134423600) (lf 155659)) (node (lf 1908903) (lf 109960827043856) (lf 1908903) (lf 1908903)) (node (lf 114912455598217) (lf 950362886474530852) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 747675606690611214) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3424537) (lf 8707908141265799938108) (lf 1138699)) (node (lf 61026184060971) (lf 123151745204252) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 74770012012552) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 7010564470111323176980) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 3490125) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 113261375242286) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 9002947931467330224136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084202545) (lf 8560090981101837107236) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12550627467) (lf 3441023) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 138554572243056) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402717) (lf 104457765781516) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 9445669805729839185958) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 9445881518900173848766) (lf 1062977062656868400) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 8265069165716397735952) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772262603) (lf 122606955397162) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 7231970431693979353102) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3309863) (lf 9445795919713545322558) (lf 24740957921293)) (node (lf 105015105904807) (lf 1008916274136809500) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192777) (lf 666607514862911496) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 7674728321559367811092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114358941237384) (lf 3359067) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550665770) (lf 15033172020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728711) (lf 738671705165299724) (lf 1728711) (lf 1728711)) (node (lf 132507192107217) (lf 8560172045895129923620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999903581552459926) (lf 1597468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8855446078252865290324) (lf 565315) (lf 565315)) (node (lf 778319) (lf 882808885621522444) (lf 778319) (lf 778319)) (node (lf 8523833403) (lf 1153014971685535786) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 9445579740334361378866) (lf 13221798021)) (node (lf 59926672416811) (lf 13422362648) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 129756532932656) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551784008) (lf 9445831922122285285390) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43433863667727) (lf 3424565) (lf 9445831958406169002064) (lf 43433863667727)) (node (lf 62125695688749) (lf 1144046255204073500) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724066449) (lf 765686706665242632) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438094895) (lf 6272640672762163413028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 113262180548666) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 855774093314916364) (lf 15101272277) (lf 15101272277)) (node (lf 16846332147) (lf 6567806593440074252326) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 116009617113100) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1098986069003108364) (lf 843877) (lf 843877)) (node (lf 70926889492541) (lf 8707746001783609655338) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1122313) (lf 3547567) (lf 7231979464182001549372) (lf 1122313)) (node (lf 59927477723149) (lf 1080958476085461020) (lf 59927477723149) (lf 59927477723149)) (node (lf 100948774286038799349235726) (lf 1153037515701092412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 9445480644649884631060) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198697611) (lf 3350935) (lf 113811198697611) (lf 113811198697611)) (node (lf 92487031319405306755432466) (lf 11543167020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (node (lf 140203773255855) (lf 8781415881189735350308) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671546515) (lf 3178869) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 123158993305676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810635) (lf 1062940778772611084) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 8707664934791293583398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369281669) (lf 900799095143366672) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 140752454680588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 1153055653616320524) (lf 1990891) (lf 1990891)) (node (lf 141304224719037) (lf 882803388063301680) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138821) (lf 115457138711701987074490430) (lf 1153025966801928240) (lf 1138821)) (node (lf 15637717129) (lf 123154966773776) (lf 15637717129) (lf 15637717129)) (node (lf 128107668971721) (lf 1004417077119418404) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 846754799298150414) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3522845) (lf 8781713131959281877052) (lf 5033271307)) (node (lf 34637904994319) (lf 1008908577555300380) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 882780298318807048) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824868412175078228012) (lf 9445534687845413175316) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44533509398543) (lf 3457359) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638307680295) (lf 138550143057966) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 9445777875628221857800) (lf 974937) (lf 974937)) (node (lf 62129722695729) (lf 7010609514903689986084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946329101) (lf 3211649) (lf 1946329101) (lf 1946329101)) (node (lf 69823216672799) (lf 8265060189303468556360) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820701) (lf 129749620228108) (lf 6241820701) (lf 6241820701)) (node (lf 16443580633) (lf 9003074048749571244070) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630585349) (lf 70927023841377) (lf 1071986461069115440) (lf 4630585349)) (node (lf 129204227498123) (lf 229400) (lf 129204227498123) (lf 129204227498123)) (node (lf 8634004080183119200394) (lf 1004407181917274154) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 8781496933888400261134) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3244331) (lf 9445669822222513602628) (lf 42334217805837)) (node (lf 131404458746027) (lf 1135019264605519900) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858317001) (lf 9445399573259522048008) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 8707800032884510294036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 105016045559979) (lf 1135030259721961524) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 846758097832804364) (lf 1826967) (lf 1826967)) (node (lf 132507057856721) (lf 8781587017975575740452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080612377) (lf 13087653934) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 950349690455752712) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1071960072789655564) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 9445534699940041080874) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 17248952545) (lf 8560172053591711318066) (lf 2617319431)) (node (lf 33538124898317) (lf 15033171992) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960662733) (lf 846774592051052594) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 7010501419716539875348) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723245044590043142) (lf 3408183) (lf 9003083092232709718120) (lf 81605370723245044590043142)) (node (lf 1369155862660497452) (lf 10603626526) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353737) (lf 8560054936911655288840) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 7231871364596804927524) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150619963546) (lf 138550948364346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843417) (lf 1062939679260966924) (lf 1843417) (lf 1843417)) (node (lf 16846315699) (lf 9002776811174164250662) (lf 16846315699) (lf 16846315699))) (node (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 14160363532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 1071971067906097164) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 9002947950159027896362) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740205138888510980100) (lf 3293449) (lf 9002866895261339729980) (lf 9740205138888510980100)) (node (lf 130304812884139) (lf 927837185984806940) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 1153044113307729988) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 8707628896098669903892) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198828687) (lf 3227973) (lf 113811198828687) (lf 113811198828687)) (node (lf 133052920774802) (lf 116559775957036) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 846766893926055972) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677893641) (lf 3187075) (lf 1677893641) (lf 1677893641)) (node (lf 11658900734477227884572) (lf 116562057658446) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 2056415) (lf 93461709930508) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 7674692302657953431590) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10846928735012479320070) (lf 1080943082922541072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 116008409235476) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 8781316789903305113614) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 1071954575231434800) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 141304358953199) (lf 1071964470836232240) (lf 1138823)) (node (lf 32438747504683) (lf 7527172381168909221904) (lf 32438747504683) (lf 32438747504683)) (node (lf 7969930299079227113608) (lf 1099000915631702052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 1044913185855242254) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3195173) (lf 9445804925813288452156) (lf 13624270987)) (node (lf 25841409253391) (lf 14227767324) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1071931485486940168) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 8560136008302017871892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288473613) (lf 3424597) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 9371900848231422787630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 581655) (lf 738668406630367244) (lf 581655) (lf 581655)) (node (lf 70926084153393) (lf 8707709969688055742500) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85837127663780156267462668) (lf 10939924496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551866543) (lf 8855392028460266979400) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 846774590507466764) (lf 15101305045) (lf 15101305045)) (node (lf 2105577) (lf 846770192460939306) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2483200005) (lf 1729453183866994784) (lf 1153052355081388080) (lf 2483200005)) (node (lf 8633913991695816810658) (lf 10603446296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 59928820162573) (lf 1062965521945559082) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 7674728318260832927758) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 3178801) (lf 9445795923012080205892) (lf 81000834017453136398098442)) (node (lf 131403384938639) (lf 1144027563506122780) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573321) (lf 6567779555349635563528) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 8707908119275567382548) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 13825065014) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002143725928598) (lf 1062930883167813644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1085498367919587536) (lf 9003056033251550101540) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509813785) (lf 13691805772) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115941660810297348) (lf 950362884595482632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838161) (lf 936853181466918924) (lf 8657838161) (lf 8657838161)) (node (lf 17114816747) (lf 8560136020396645777450) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 9445669812326908952626) (lf 11208302727)) (node (lf 26941055082509) (lf 1080987063388209176) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1099000916571226162) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175145189) (lf 9002749779680795328532) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365063) (lf 3391803) (lf 9445831974898843418734) (lf 87420906365063)) (node (lf 1369155862660481040) (lf 112160789856286) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8855446076609906966728) (lf 882780298319101960) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735727) (lf 9445480653445977653284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558232961156) (lf 3342701) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064504365) (lf 113263120072776) (lf 33539064504365) (lf 33539064504365)) (node (lf 680011) (lf 765703198936973324) (lf 680011) (lf 680011)) (node (lf 68727329169461) (lf 1044926379994775590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 55528894341157) (lf 1080943082922508304) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912811079) (lf 116011227922444) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 1071984262045827084) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 9003056036550084984874) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9731907719) (lf 3244301) (lf 8707746011679214305340) (lf 9731907719)) (node (lf 129753983303844) (lf 1144009971319816220) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405532717199) (lf 1062977070374420584) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 882786895388868628) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574581174410) (lf 3375433) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834773) (lf 139649520484396) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 9445579717244617195528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 1044925280483147812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946378259) (lf 3416479) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198956) (lf 139651802185806) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728667) (lf 882798990016725004) (lf 1728667) (lf 1728667)) (node (lf 2023667) (lf 9002857875967457067046) (lf 2023667) (lf 2023667))) (node (node (lf 11745419399) (lf 94567664025616) (lf 11745419399) (lf 11745419399)) (node (lf 99135754527527676485877828) (lf 1153037513016737812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 738668407435853838) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131228) (lf 882808885621522480) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 9445872510601273245884) (lf 1098981670956531760) (lf 90119)) (node (lf 11208532105) (lf 1080943082922737680) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 116009482977316) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 7674584203072756809742) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3358995) (lf 8781587031169715273788) (lf 13490004101)) (node (lf 26941189349415) (lf 102258474139676) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 666607512983797768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1098959680723877908) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3391821) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 102266258800686) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 8560226073697495678984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 6936777502612443775012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 131956428636256) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 1153014971685486604) (lf 1810525) (lf 1810525)) (node (lf 16577896681) (lf 8560226090190170095654) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 1071971067906097200) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 8265060158517142978576) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 1062965521677123622) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 7674647253467540111374) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3162407) (lf 9445669818923978719294) (lf 24740957888523)) (node (lf 34637770711055) (lf 918844280247222300) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 6936615357632695353352) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 7231979442191768993812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398537) (lf 3408215) (lf 44533509398537) (lf 44533509398537)) (node (lf 33539064487979) (lf 13690830900) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 1071934784021839884) (lf 1777863) (lf 1777863)) (node (lf 111225898279994892218925104) (lf 9002866882067200196644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 105014032031887) (lf 548888) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044446) (lf 8855392031758801862734) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353229) (lf 1098976173398310924) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 1062942977795948586) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 141304359002337) (lf 8560136024794692288562) (lf 13221568645)) (node (lf 26941055131685) (lf 123151745187864) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 122608297689136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 9445795893325266255886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603766799) (lf 3326257) (lf 9445777915210640457808) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 1135030259721961500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595473) (lf 9445471630853560107016) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574799) (lf 9003083046053221351444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 17046683702) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 90163174998028) (lf 6510288969) (lf 6510288969)) (node (lf 7986913395) (lf 9445804912619148918820) (lf 7986913395) (lf 7986913395))) (node (node (lf 6509764625) (lf 15033720928) (lf 6509764625) (lf 6509764625)) (node (lf 125908377215173) (lf 122605478772748) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942040) (lf 1044942872669356044) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2072701) (lf 8707718980185845383210) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 9445795913116475555890) (lf 11208417415)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 1098981670956720188) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175145161) (lf 8560036929110215540756) (lf 16175145161) (lf 16175145161))) (node (node (lf 113811198713999) (lf 3244349) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439150206995) (lf 138549069316126) (lf 32439150206995) (lf 32439150206995)) (node (lf 8855446076609772716176) (lf 1098953083654111240) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773452495) (lf 7674611236765148987428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563219) (lf 3457393) (lf 2080563219) (lf 2080563219)) (node (lf 68723570860061) (lf 139651399532616) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608356753915930) (lf 882796790993436684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724936101521842143284) (lf 7231925408891845099558) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88255274414894044026257412) (lf 79168461307920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503843527) (lf 127558314950668) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 1153051255569743884) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 9003083058147849257002) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 548875) (lf 115457138711704186634747998) (lf 1062953972912341040) (lf 548875)) (node (lf 15637733513) (lf 112159850332176) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906181) (lf 1004406082002976804) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 6936723447322287325198) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3490073) (lf 8781695117560772362300) (lf 1006739467)) (node (lf 34637904994343) (lf 138546787041308) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 801715503818178568) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 7674647256766074994708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3359055) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363464594523139899412) (lf 116559910174766) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002017000365523092) (lf 9445669789237164769288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 8707664933691781955620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 837756402512576650) (lf 3473791) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 139654083887216) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 107756703318028) (lf 6510321693) (lf 6510321693)) (node (lf 2023657) (lf 8781695105466144456742) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1071984262045827120) (lf 1089541)) (node (lf 129204361732267) (lf 8855364976076177129488) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980235) (lf 950357389318963242) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 7674692289463813898254) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3326247) (lf 9445804926912800079934) (lf 42333143965709)) (node (lf 96218744414351) (lf 1080973869248479260) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 6936642379230459625480) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 8707745989688981749780) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13959831694) (lf 3391835) (lf 13959831694) (lf 13959831694)) (node (lf 94905178124558541550665754) (lf 16107044916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 747678904554258444) (lf 2023635) (lf 2023635)) (node (lf 132507192074449) (lf 8781532974780047196196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459918) (lf 10940039198) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 9372026969911710318676) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 936852081955274764) (lf 1040479) (lf 1040479)) (node (lf 8255332411) (lf 6936777505910978658346) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 882795696851320965) (lf 17249050865) (lf 7674701316454277955634) (lf 882795696851320965)) (node (lf 33538124898341) (lf 13690830872) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 130856044576816) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 738671705970737172) (lf 16175145191) (lf 16175145191))) (node (node (lf 81604190059559036492267526) (lf 3506485) (lf 8781713156148537688168) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 94568603549726) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 6936741458422261956616) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 747687701318516772) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190542357) (lf 3228009) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 116560715481146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 882795691481792524) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 6936741474914936373286) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 122606686879756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 1153029265336860684) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 9445615764733333897258) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40133852209157) (lf 3178761) (lf 8560145037491505184828) (lf 40133852209157)) (node (lf 90673421238059478307602444) (lf 11677319196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465358) (lf 1153044112770859068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 765693303735009300) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911367) (lf 3547567) (lf 96217938911367) (lf 96217938911367)) (node (lf 133603213598867) (lf 109962706092076) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 8707664918298619166728) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 9002776810074652622884) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546503) (lf 3277173) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 131955086458956) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056413) (lf 1071947978161569804) (lf 2056413) (lf 2056413)) (node (lf 16980549861) (lf 8781451911086266007590) (lf 16980549861) (lf 16980549861))) (node (node (lf 1026915284114751620) (lf 918813493921284112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 950352989393338382) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 666610813397794830) (lf 1925315) (lf 1925315)) (node (lf 141304224653533) (lf 936846584397054000) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 936856480001851440) (lf 1204357)) (node (lf 1908873) (lf 131951059927056) (lf 1908873) (lf 1908873)) (node (lf 119311039013001) (lf 1062965521542905892) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 855761998687109134) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3473695) (lf 9003074060844199149628) (lf 2885804043)) (node (lf 61027123601455) (lf 13422362652) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434569) (lf 936823494652559368) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623227781164) (lf 7010609506107596963860) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1140957193) (lf 3490127) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 139649654702126) (lf 65425170161703) (lf 65425170161703)) (node (lf 680007) (lf 9003074032256896827400) (lf 680007) (lf 680007)) (node (lf 70926084186161) (lf 7231970443788607258660) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 4093878293) (lf 3244417) (lf 4093878293) (lf 4093878293)) (node (lf 69823216607263) (lf 8855355999663247949896) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 130849266073612) (lf 8389369933) (lf 8389369933)) (node (lf 2007273) (lf 9445795906519405789222) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409392645) (lf 70927023743073) (lf 1099008059235991600) (lf 1409392645)) (node (lf 102816082649227) (lf 116553869918232) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 950367284923760682) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 9002857862773317533710) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3309867) (lf 8707908145663846449220) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 954876376337989660) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085573325) (lf 6125057697579801018376) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 8781587009179482718228) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559963) (lf 12482723894) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023623) (lf 882786895388639244) (lf 2023623) (lf 2023623)) (node (lf 141303419347153) (lf 9002947946860493013028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080612369) (lf 1335348) (lf 2080612369) (lf 2080612369)) (node (lf 46734412161093) (lf 950352988990685192) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 1098981670956531724) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 7010609518202224869418) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617368583) (lf 1157564759124345056) (lf 8707746006181656166450) (lf 2617368583)) (node (lf 59927477723179) (lf 16107044888) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 846774592856358962) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908967) (lf 7231862348601457147924) (lf 1908967) (lf 1908967))) (node (node (lf 87420906365067) (lf 3424567) (lf 9445804950002544263272) (lf 87420906365067)) (node (lf 11216124826914795126800) (lf 10603642910) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085524113) (lf 8707628889501600137224) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 7674593222366639472676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10000416900) (lf 3195245) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777865) (lf 1071946878649925644) (lf 1777865) (lf 1777865)) (node (lf 9224480056519836713138) (lf 801731996492890150) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1466531) (lf 79166716444688) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 14965669900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 1098992666072973324) (lf 876611) (lf 876611)) (node (lf 114852675792889672658288700) (lf 9445669807928862441514) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740205143286557491204) (lf 3326217) (lf 9445588753031174275132) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 954858784151683100) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 1098994321514725456) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 9445498659048394145812) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 3260741) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089973376418857106) (lf 123156845821996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 8560136001704948105224) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 855774093315014692) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330573011789929414664) (lf 3219847) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658900734476825231388) (lf 123159127523406) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1826971) (lf 801734195516096524) (lf 1826971) (lf 1826971)) (node (lf 1135041812513980628) (lf 8560136018197622521894) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10847144912193109418018) (lf 1134986279256293392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 122605479002132) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 9002677718788222386190) (lf 1597603) (lf 1597603)) (node (lf 139104664527037) (lf 1098976173398310960) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 1098986069003108400) (lf 1204359)) (node (lf 58827026571307) (lf 7600959357463881646096) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560226109437932765320) (lf 1153044111160246308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1062927584633159694) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3227941) (lf 9445831947411052724284) (lf 11476885643)) (node (lf 61026049810471) (lf 15033171996) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 1098953083653816328) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639757) (lf 8707709960891962720276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435957261) (lf 3473749) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 442420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974871) (lf 78068546912268) (lf 974871) (lf 974871)) (node (lf 62129454063665) (lf 8781496945983028166692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 9664225296) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 8855446071655795523656) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 936846584397053964) (lf 15101305037) (lf 15101305037)) (node (lf 2105561) (lf 855777391849898026) (lf 2105561) (lf 2105561)))) (node (node (node (lf 4630683653) (lf 1729453183866896480) (lf 1153055653616320560) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 11543085080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1071972721200316458) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 8781532962685419290638) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3211569) (lf 9445804930211334963268) (lf 81000834017453136196747268)) (node (lf 131404458745999) (lf 1008922871206674460) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595529) (lf 6936714436824497684488) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368015970476) (lf 9003056024455457079316) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 14227767350) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 1098959680723648524) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837136) (lf 9445777891021384646692) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6509813777) (lf 13826023502) (lf 6509813777) (lf 6509813777)) (node (lf 97926681115943859833552900) (lf 1004407179635572744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106390194929471084095537232) (lf 1062953972912341004) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17114816699) (lf 8707709972986590625834) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 8707908135768241799218) (lf 13355786375)) (node (lf 59926672416805) (lf 783713199668314140) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298815690) (lf 1153044112099770418) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1908965) (lf 9445471637450629873684) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387271) (lf 3440955) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466419) (lf 113260301500446) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 936823494652854280) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191861423) (lf 765702099828031524) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116558232961156) (lf 3285391) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007699) (lf 91262686642188) (lf 1007699) (lf 1007699)) (node (lf 64328208916533) (lf 1062940778772693030) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10773132750418740527108) (lf 711647907975233552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899528711) (lf 122608297689100) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 1099005860212703244) (lf 1990885) (lf 1990885)) (node (lf 141304224768237) (lf 9445777894319919530026) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 110510650499207) (lf 3293453) (lf 8781532987974186729532) (lf 110510650499207)) (node (lf 129754989961386) (lf 3624304668) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405532684431) (lf 1153049062921994344) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 936830091722620948) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581174406) (lf 3408201) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299827) (lf 7527172396562072010796) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307415701) (lf 7674701293364533772296) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202605) (lf 1062939679261065252) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1946378251) (lf 3441021) (lf 1946378251) (lf 1946378251)) (node (lf 16912982202) (lf 123159530176596) (lf 16912982202) (lf 16912982202)) (node (lf 2056395) (lf 1044928579017981964) (lf 2056395) (lf 2056395)) (node (lf 2089207) (lf 9445579733737291612198) (lf 2089207) (lf 2089207))) (node (node (lf 15503581351) (lf 7527046280379342618640) (lf 15503581351) (lf 15503581351)) (node (lf 99135164195684672269221896) (lf 1153044110086504468) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 6567779558648170446862) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345131196) (lf 936852081955274800) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 1153024867290284080) (lf 155655)) (node (lf 15637733541) (lf 9664118800) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 122606552743972) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 8781388847497343172622) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490069641) (lf 3277077) (lf 9002947960054632546364) (lf 13490069641)) (node (lf 34637904994347) (lf 442396) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 738665108095467528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 1153002877057630228) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175854093) (lf 3440973) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299813) (lf 109962840309806) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 8707800026287440527368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 7010564478907416199204) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 138553498501216) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 97859890708492) (lf 6510321749) (lf 6510321749)) (node (lf 2023669) (lf 8781587019075087368230) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 9445881521099733975230) (lf 1098992666072973360) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8855355968876922372112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 1062972118746890278) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 9002812826777043746830) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3211559) (lf 8707908142365311565886) (lf 42333143932939)) (node (lf 61027123585063) (lf 927851479636181020) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750395921) (lf 7674485120582419595272) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 8707718968091217477652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 13825065012) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 1098956382188716044) (lf 2023641) (lf 2023641)) (node (lf 132507192107241) (lf 9445588739837034741796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014031999119) (lf 1597464) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 9371900865823608832078) (lf 139650795946142) (lf 139650795946142)) (node (lf 1135030266232471756) (lf 1153019369732063244) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8389615675) (lf 1071950177184907306) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 17249067249) (lf 8781496953679609561138) (lf 11074183301)) (node (lf 33538393350187) (lf 442392) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114897932) (lf 107757710114864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 9003083042754686468110) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43432789811215) (lf 3162419) (lf 8781713142954398154832) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 1144037459110920220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085556937) (lf 6936723444023752441864) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574767) (lf 9445804903823055896596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 109963645616186) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 801730896981164044) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 9445831934216913190948) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 116009482878988) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942032) (lf 1062957271447273484) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 68727732084797) (lf 7674728333653995716650) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 9445804920315730313266) (lf 13356032135)) (node (lf 59927477723173) (lf 918828887084204060) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 1099000917242314812) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908937) (lf 8707610881700160389140) (lf 1908937) (lf 1908937))) (node (node (lf 96217938911371) (lf 3277117) (lf 96217938911371) (lf 96217938911371)) (node (lf 63225878454323) (lf 139648580960286) (lf 63225878454323) (lf 63225878454323)) (node (lf 696403) (lf 1152996279987863560) (lf 696403) (lf 696403)) (node (lf 140203773452463) (lf 8560054952304818077732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691241495) (lf 3482023) (lf 3691241495) (lf 3691241495)) (node (lf 33538661785629) (lf 113263388508236) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827037) (lf 936839987327189004) (lf 1827037) (lf 1827037)) (node (lf 16980549875) (lf 7674647266661679644710) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611185285) (lf 837748699420655632) (lf 11611185285) (lf 11611185285)) (node (lf 13893165191) (lf 129756532932620) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 1099009158747635724) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 9445831937515448074282) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634616894) (lf 1071961172301299760) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 113259361976336) (lf 1351817) (lf 1351817)) (node (lf 119310502109321) (lf 1004407181514620964) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 6936741461720796839950) (lf 15906709733) (lf 15906709733))) (node (node (lf 1812045835) (lf 3522841) (lf 9003056046445689634876) (lf 1812045835)) (node (lf 26941189316623) (lf 12482723868) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 846751500762972168) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 8560090972305744085012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3408207) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950764785684) (lf 123156980039726) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729171) (lf 8707908112678497615880) (lf 729171) (lf 729171)) (node (lf 70926084186217) (lf 9002812838871671652388) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944730714125) (lf 3506559) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307647519) (lf 139654889193596) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 114354578391052) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 9003056034351061729318) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 2105473) (lf 1099005860212703280) (lf 872488965)) (node (lf 102815948431499) (lf 8855446040869469945872) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 950362886877184042) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 8560136005003482988558) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3162411) (lf 9445831948510564352062) (lf 42334217707533)) (node (lf 131403384971431) (lf 954875276826345500) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 7674512142180183867400) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590605) (lf 9445615752638705991700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358941237384) (lf 3440987) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 16912449588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 765693303332175884) (lf 1728663) (lf 1728663)) (node (lf 141303419363537) (lf 9002893903664964468772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552427150) (lf 13087522846) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 116007603634184) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 1044938474622779404) (lf 778271) (lf 778271)) (node (lf 8255266875) (lf 8560090984400371990570) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1105927) (lf 17249050849) (lf 8707718984583891894322) (lf 1105927)) (node (lf 24741897609229) (lf 13825064984) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 140751649374256) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 6567779561946705330196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723237347941498886) (lf 3522869) (lf 9003074085033454960744) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 783713200071098398) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 7231889363602151653384) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735787) (lf 6936723459416915230756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777877) (lf 936838887815544844) (lf 1777877) (lf 1777877)) (node (lf 16846348531) (lf 8560054953404329705510) (lf 16846348531) (lf 16846348531))) (node (node (lf 1351843) (lf 16912769148) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 116009885581324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 1044949469739221004) (lf 827459) (lf 827459)) (node (lf 68727329235005) (lf 8560226092389193351210) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 40133852274697) (lf 3211529) (lf 8707718990081450033212) (lf 40133852274697)) (node (lf 103915460059301) (lf 900815587817930780) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 1044951124778221630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 6936741465019331723284) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 3178821) (lf 113810124955783) (lf 113810124955783)) (node (lf 102266595197074) (lf 112161729380396) (lf 102266595197074) (lf 102266595197074)) (node (lf 1990867) (lf 7010609499510527197192) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 9445498667844487168036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86871553228934) (lf 3252619) (lf 86871553228934) (lf 86871553228934)) (node (lf 11658617006051033448476) (lf 138552156323916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810587) (lf 1098969576328445964) (lf 1810587) (lf 1810587)) (node (lf 16980549845) (lf 7010609516003201613862) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368103) (lf 927820693310242832) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 950362884998135822) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 6936642382528994508814) (lf 1925283) (lf 1925283)) (node (lf 141304224653501) (lf 1044932977064558640) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1335429) (lf 141304358985967) (lf 1044942872669356080) (lf 1335429)) (node (lf 127554490237064) (lf 138548129792016) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107132035209) (lf 1062972118612672548) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 882783596853985294) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403045515) (lf 3490079) (lf 9445795918614033694780) (lf 10403045515)) (node (lf 61026184060943) (lf 13690830876) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523123217) (lf 1044909887320064008) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091627) (lf 7231970434992514236436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175837705) (lf 3375445) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437260579116744491030) (lf 7822347324439237607470) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974931) (lf 9445795890026731372552) (lf 974931) (lf 974931)) (node (lf 62129722499121) (lf 7674692301558441803812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4093878285) (lf 3277185) (lf 4093878285) (lf 4093878285)) (node (lf 11732696719070832476190) (lf 8265069196502723313736) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241755165) (lf 134148203610124) (lf 6241755165) (lf 6241755165)) (node (lf 2007257) (lf 9003083055948826001446) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2483134469) (lf 70926889525345) (lf 1153051255569743920) (lf 2483134469)) (node (lf 129205167055019) (lf 123151744991256) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 950373881993625642) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9445579720543152078862) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3326251) (lf 9003056050843736145988) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595533) (lf 6272631650169745866760) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 9002947938064399990804) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001528627387) (lf 13422362678) (lf 138001528627387) (lf 138001528627387)) (node (lf 1630359) (lf 936830091722391564) (lf 1630359) (lf 1630359)) (node (lf 141303419314385) (lf 9445669804630327558180) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6509813789) (lf 12483584058) (lf 6509813789) (lf 6509813789)) (node (lf 55530505183301) (lf 116007603929096) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 1153024867290284044) (lf 1826975) (lf 1826975)) (node (lf 16980598971) (lf 7231970447087142141994) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8560226096787239862322) (lf 9597689991)) (node (lf 59926403964941) (lf 16912449560) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 1004406082942500914) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 7674584206371291693076) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 3506487) (lf 9445804952201567518828) (lf 96216999387275)) (node (lf 11216124826914795126800) (lf 102265185058846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178546321) (lf 846751500763267080) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058031) (lf 8560036937906308562980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116558232961156) (lf 3244397) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 9298167921729048674362) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 1098968476816801804) (lf 761931) (lf 761931)) (node (lf 2007157) (lf 846767993437683750) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 79168327057424) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 116011093688332) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1153035862406725644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 8707908131370195288106) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205143287027277830) (lf 3178765) (lf 7674728343549600366652) (lf 9740205143287027277830)) (node (lf 103365704237220) (lf 1008901980485435420) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912858267791) (lf 1153044114113036368) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 801722100888240148) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600770206283894702214) (lf 3293509) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 131952938975276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 8707709954294892953608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 882795691481890852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 131955220676686) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728715) (lf 846770192460890124) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 8707709970787567370278) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144907794593103878) (lf 1143993478645252112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 950362885400789012) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 9445399576558056931342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664395965) (lf 1153019369732063280) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1335431) (lf 140204578889919) (lf 1153029265336860720) (lf 1335431)) (node (lf 32438747488267) (lf 8265042144118633463824) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262138234951729288) (lf 950352991003951142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1098956382188994574) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3260709) (lf 8560172060188781084734) (lf 13624500363)) (node (lf 34637770743823) (lf 16107044892) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395977) (lf 1152996279987568648) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 8781496937186935144468) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398541) (lf 3490133) (lf 44533509398541) (lf 44533509398541)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 801718802353078284) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926083956785) (lf 9002857874867945439268) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4228112399) (lf 13087408144) (lf 4228112399) (lf 4228112399)) (node (lf 140200551768223) (lf 8265069198701746569292) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980386013) (lf 1044932977064558604) (lf 16980386013) (lf 16980386013)) (node (lf 1908953) (lf 882798990016774186) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630814725) (lf 1729453183732678752) (lf 7010609522600271380530) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 11677319192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 1098994318964588586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 9445615749340171108366) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098436) (lf 3244337) (lf 8707908152260916215888) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 1080980466318344220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858284177) (lf 7231862342004387381256) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298226494919463764140) (lf 9445777882225291624468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 3162467) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 15033172022) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288981) (lf 1153002877057400844) (lf 6510288981) (lf 6510288981)) (node (lf 1153054011731804368) (lf 8781713118765142343716) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1946361873) (lf 14227767363) (lf 1946361873) (lf 1946361873)) (node (lf 117111747322053) (lf 950373879711924232) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441489) (lf 1098982770468175884) (lf 141302345441489) (lf 141302345441489)) (node (lf 16846315707) (lf 8781496949281563050026) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 8781695112063214223410) (lf 10134610055)) (node (lf 33538393350157) (lf 10603446300) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464516) (lf 950367286131720252) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15638241481) (lf 747678905225494548) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431687) (lf 3506491) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 116558836432926) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855378520966094717072) (lf 1044909887320358920) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773485263) (lf 6567806592340562624548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14228299908) (lf 3342703) (lf 14228299908) (lf 14228299908)) (node (lf 68723570860085) (lf 123158724870216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007691) (lf 801731996492808204) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798484) (lf 1071947978161651750) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348927599370608674) (lf 774698303697944592) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13893181639) (lf 116011630624780) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 1153049056546455564) (lf 1876163) (lf 1876163)) (node (lf 141304224768189) (lf 8781713122063677227050) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13490004103) (lf 3326221) (lf 9445615774628938547260) (lf 13490004103)) (node (lf 1062952877763674276) (lf 426012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 1153052360651571310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 1044916484390125588) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574514024582) (lf 3424585) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 8855355984270085161004) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 8560145008904202862600) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1071946878650023972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3959660571) (lf 3473789) (lf 3959660571) (lf 3959660571)) (node (lf 16912982188) (lf 131955623329876) (lf 16912982188) (lf 16912982188)) (node (lf 1663131) (lf 1062942977795899404) (lf 1663131) (lf 1663131)) (node (lf 2023655) (lf 8707718977986822127654) (lf 2023655) (lf 2023655))) (node (node (lf 15503515783) (lf 95667175669776) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 950350791846445092) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 6936714440123032567822) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345000124) (lf 1044938474622779440) (lf 9445872513900345000124) (lf 9445872513900345000124)))))))
set_option maxRecDepth 524288 in
private def p37633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32546818caf075617fc17d830319e6342c8c78cd122de45a48a482e3116610d421e885f1a0e250c3fa85d70cd21afa8c7cd030bfe189c8c686770fea08fc35c83330df233f418981f52287450c452518d9a063254683845b087a2bba8c5d13d042234141018cc90c4e46140278ceb039e07b42fc861b0c42187c6838d031a160eac3a38947136233424fec85f115126c60e781ed0c42340c30d8d0719ba325422d843d136227f24a3c75f0cda22dc2eb8867128d44f666e918b227a33428c5c243042234141018cc90c4e46140278ceb19ba073c8c3918b1a1246340f685db0bf2186c310861f047e341c6818d0b04c219ac1d5874719e6175c199894119fa217418988a703e946368c582430422013c6758cdd03d6011c64a8caf04c6097c1818d0719e6342c33b87f50d721e4439f518ba30e090c1018cc9230a013c67581cf0cfa08f415a82b3194e33f402a831303e62294453885910ba252442d918b03da00b40258047192a340c657808d075604d4007518b842234141018cc90c4e33742fc861b1a0e46263898642a30f090c66e81cf002607b464a861b04c6341a8c2c04f19d645ec101912aa30710d421e91111a0545ee1418cdd039e45ec67e820304223324148828f1a12329c33e8099048208f4199834703ce33cc17d82fd195e342c13887cb992a341466e8d070e26341c67987911a1a1d043e58b8b100216948888b6d087a340a8c0c3af00c611f431b83eaa2f7337414682f584063322027c1cf05ea32bc023804f03da177486f514ba29633423afc66d0449013e17a8caf027a011c66e81cf04861d7c668917b04060844664912b1a0a45ac31390df115e22c445985e50bd617c43a1874d0f7e216442e885f1a1622ec45389430bfa07dc89c8009009e329c2eb802b0cde19b40c58d091a0e09d41a982bd05a61be438d86ef103a34328bfc6b722fb19cc33a8582a2d745ac66e517b85ea32bc09e9179839e0bba8b6d16d19a11d7e17a8caf027a073c17782711a0e090c09e804719ba073c1a0822f19fa1d7c2f8802b009e080c1088cc91a0a0a34313871303ee45de1699145914a25cc45d475f839e437a17accdd0ebe334417a824304de09c46798d070612342c10182111992341431385fb0e2645141a08cfd051a0b4c45f885f129a190a8a2c74d039e0bc217ac1cf228a176c2ee861f1a160c24679833905ea008c11f5145839e07b40098015228a0bd42f5823ea28b0ce4679830922ea342a3afccdd0ebe44f61248c948ebf45141088d050432080c8958cc919ba1d7c30d8621227a341c681843d192925ae45d82d48ebf45d468585fd0c4e33740e781ed002a00b402582f3192a340c2f5874322d20eac27a9149115e10d421e88591a0e25ac35f87c50ebd45d60e7861f0e9a07b400a82f2a28b086466e824304060844664912b1a0a189c8ba8d070cda17ec3899145044945d61218cdd04ea33cc64a830922d2342c457885911761e4468691738e360b4a8b8c7c506e545be10c916d99ba080c1088cc92256341431381f5114e2174458916b992a45a604882490445459e453916592ea22c28b1d15b10ed45861d6804b0c420f428afc3ad009618841e9515d8a9e142a8adc973115d456633b86ba88c3006c11e445b88c215ac22d5157885a117243ec93310f9455643d88f392de23ca8a9c74d05e945464ab914f92de22728a6c681013e08fa8a5c33919e52bfe30f874d05ea00540f649b1813219044d881ed0bb6186c11e8d07056a1c4c39d8afea29302444778859114a22bc0fa822305be0c7c1778cea91df21dc47780bd02a20ef28a3c227228b22bc8a1c85922832524321513f90be250c2eb513d8bf2186c683866d0e26089434888af12e6254a89dc2ef05e200542ee81ec93fb3254653812b020e27f2360c59b0a96170a35ec6bd0bb61b0289cc1cb00aa0a6c0fb40fd8c321fea07dc0fb003603f289bccc119e60c146574a1d943a44e489b84a1091628b250ed13b226e28842478a1ca27744ec5ca8491173144ee254849d172144e625784a3092e2e8289bca23144e125450d4e59a26e39641848f18a26f0c1c1858e9aa26b014c31381f6a267027c2c151318bee1b5435d512f8a46148404b809b0b0544b604c8677048124064b38900a257332466e828519a144a62d8855109aa170a893c5b109d6152c29d51258b62154c42985c4a24716cc881440d855e4482200c40d080214ea890c67d0de1447e5ed8bdd0a75447641186f2a23719fc11e511986aa445e3e087bf0bed445687981b122270614015442387c20f8c100441d8846149420e5111875a140c30e83d4a21f19ec33c8582a21b24dc325c97b1231192632585cb0c91442e0c280a0a21325ec49b4915884e110240fc5b50a76207c2c1486990d22452883c5b307be10a42598480a20b1edc114837706a5440e1ef8484a2030f7c2d884bb090143fe3de8828a1fb16c4263859d0b8143ee3db8802a1f329241cc8a3e8deb19f412046f38dea178c37950f782fe0d7419650f58d02160a1a7c33f013a08fa1a6c34f0b020d32879c16b030606c2878c2bb040143be34e86af0bed43b634f86b10bed43ae0c381aaa1d30b7c18d50e782c6053c0ba50e59a12341c3808cdca1c717bc2ed90e1808e07b286fc13d05e543760e381e09927437401b8031192543766a6802f197d) (ReplayFast.packedGroup 6 0x18417b8ca70bd60a248d5512b8506178c31c82411a120a2c66841e399ba075466481e305060a3c8958291051a329c6848cfd013219f41a0824083c733740278cc1038e078c4b9889912da44dc0f0802d007632bc09e8154a26f013c8da8cc092db013c660895784b63252472c13d02b920160278cc106b209643498d0b03aa1d340278cc1038e20140ee90df226d20160278cc10ec700dc64a4693838e182c18381de87ab023408380b483c7332466e81d5009e33040f182ef05e61d34685914b009e3304305831f038e0c8c668833919e60c1c0ef889b12ea22f48c882d0864722bc45282250446174400281f683c722bc66e81d5009e33040e38023002a00a40998143028204f4657803b0646239417885dd0bd61d0c3a987510e9a342c305830b03c6227444f896f12ba255c443896d2376465411f869319e609cc68383d50ec61f141be43d5809e33043058bbf178213cc27a8d0307a60f5420084351a0a1c4c3484693809e3304185860b237a341c3e688050d2546f60278cc1061600ec5df8bc1192a06640a984f309ea340c4ad83d4a32b013c66081c7115e33448ca8226a377013c6608243048a08fc66848e5809e3304472914b84b209148a548e5863e013c6608caf0076071c1128cd1067233cc89b81dd113a25bc472819506dd0c8e0278cc1027a32bc01d88af114a332466e81c70b9a17440fa81f7000a01546538323063e46dc668833919e644dc12c81e3113a25bc472836f033232528dbc1c7048a088a191c04f027a32bc0a0802319ba075417885dd0bca1d4c3a8874d1a1646dc6838323042d46de334866d236e46ae1208cd08647013c660830b0cd22efc5e08323048233443378d090e4e1bc423e91aa8647013c660803b038e17340f1889d12de239443d889b12ea22f43348bc12376334433782451a12088c15e8cfd06460e1c6798b31104e1fbc1be51bb809e330401d823f048609cc64a8cf303320dd405e82d30f8a10d48dcc6f90d6d46de336866b19a20ad468451b58c1646ce30081eb1a1546c630390dca35f18040f551ad8a9a14ea8d5c79f0a7546a60e381dca34f013c66083010f2a342a8d2c0372347180486e519fa33e340a8d0c63d0a75467e0278cc105fe0c046578d0b233b0124888519b83a2013c6608cf3226e0be41838ceb1a161d3486f400d844e00342eb494d92de25328ccc6710d71465e0c58189005546560488c94a327072c45288af03ee001411351918236325243cc97510f1463e2d287fea31b22cc4fe9138a31717ac377518790ae003a8c2c10705a1460e452897322f722ec168517990b6003a8b8c12b020e28128b7c61b0d7145b64b788e4809f32540278cdd0262046c500516b8bf6190a8b3c1a701e945260e4828303ea07dc189805519fa0ac465351478c4a1c1c321513d8cfe160a0f6c1cf03d944ee8a282d8a1c304446534aff8756182427a83bc9363073c870495b88aa11342c1488f92e6231a435c86b111d250e2be845c900b1d8c21a89428ffb1ff42b68804928f046c05a494389e613d41ea8d0291c70eb41ea486780ce14ea42fc95d12d91a5643c82f592ea22f2173c1cf15fd013e34a82f5009e0c7c66e81cf040608446648d050c4e0b9c30f81ed002a00b4025804722a632546818caf19d60eac2ff82fb19e6217c668912b0492452421e837b0fea341a42fc1cf05ea013c18f861f03da3254025801319ba08fc33b8d0704c64632173cd0b05ce217c67542e7842234142fe82031992189c34a82f5009e073c17382df060632bc02381ed0c3618846838d030756219c668912b0cda07d42eb88a712ea2502433d0e3008e0bd4027831f039e08fc8c389b090bf1a5417a804f063e21660e7913a8d2b0bd40278cdd039e090c34a8cd110b233ac1018211199244ac682862710be33cc13a8c951a0e024433685fb0e26451a42fc31f05e20bbc3a6813d1a160c2465748598d2a334412182f5009e0b7c1928cf304ea325468380910cda33441018211199244ac682862703ea459c113469583ce090c17a804f19ba09c41378d0719e632541af885919d60bec8bd82fd05be32bc68582030422460c6648d050c4e07d42fd8713115a1a5442ec86712b5216617a804f063e073c42c813d195e0c24685874d05e1216617a804f063e45e23e5c97311490bd60e482f483d71e54682404fa30a013c6758cdd040608446648d050c4e44f40f581e710ba09bc1388cf31a0e0bec17e85fb0e2632bc685885f0f9600241d585d503ee340c452911110b210d44a9869090bf0b8c42f47cb99ba08446828d070e26080c66486270f96217e8bb81f48f9733741088d051a0e1c4c2fd82031992189c1898cfd10be2164452893f0bae19a43e581f700aa329a3e5c211039e02641588241068e1f2a42fc8bb05a5217689e82111a0a080c6648627230a013c6758cd122da45ac17188b110ba229c0fb800910be341c2fd894690bf080c66482111a0a189c8c281eb19a245ac458885d114e07dc0048005000222cc42f8943115e21640278ceb22da0b8c0f381e9227a337413a8cf3192a0bec17e8caf1a16238c681850302bd238e45d88770bfe175c334916f11c6046c05c48e391c622ec21a86b722e202b4168516f8df20b4a0f5d13d042234141018cc90c4e46140278ceb19ba073c8c58013002a00b402581eb008e)) (q (ReplayFast.packedGroup 6 0x2222191c55306451d7e31688248d8344244bc45d389d61dc488785f6872f1d9c3b685f6864f24f444b43238b3e213c2e242e98f4a1f52172c5b10d81078601f81e0856f16841df8506844b01cc452897310d907d633e86ee83d745c43a680290bed07763bf91a0801b074c1a791330479001e0278cc119ba255c1728cdd05060034675804f1982071c15b81eb000e33240ee889912e622bc463822505d6002c8db81f4844b07ac0ee889912e622bc2e981eb000e332415b82e519ba0a0c0278cc1038e08940faccd1055a43820f9c93d111907ae0f58cc90416013c6608cdd0506071c682860103e634348b988bf12de22748ca41f3809e3304006876319d507ae0068ceb009e33040f58cfd0506071c18981f31a0a180431381f5114a25cc44c919483e700348d38cea800f013c660800d19d607ac67e831305ca0a0c0e381dd113225cc45288c703e6001c17442b785ca33740f58cfd05060034675804f1982071c1938ca7056e332415d82ad1a1233443378225116225d445e82d0856f0c4c16888bf12de0adc191432799ba07ac67e8283001a33ac0278cc1038e0c9c664831300aa0b448a281f2864f0034675804f19820c9c686875f12de0e5c3b1c3010f22342a3afccdd050622fc1684397913a0772193c2e519ba07ac67e8283009e330419388bb12e622bc4748acf19a20abc684880b033e0e5a193ccdd05060b42172ccdd05ca32540278cc1006e096c0e3832703c21804895432799ba07ac67e800d19d60c9c66882e5055a329c64a8107011a013c660803704b60abc684832119e60a0c44d889d12ea25bc45e887b05aa02e437c90e50e0e10d433b82731a0a173e30786ba85cb07ac67e800d19d60c9c6688cdd0506013c66081c719920c4c1728ca7056a342431481f5114a25cc44c8c95009e33040068ceb038e096c01b81dd03c20c048d942e599ba013c6608cc9001a33ac0f58cfd06260a0c0e3805503e62294453897312ea226442d896d03ba0b9464a8037011a07842e7800e856f172c0e388a903e907ae0068ceb009e33040e381eb19920aac15c82b719ba33446848ca7048a4724459896f113a07741808d0b235e466a0f5c283001a33ac0278cc1038e1d8c66888051a0e181c33682511a060c0468581eb05be0c8c4b788b3044e000c00281e1127e07ca191c1c7113a22a40f0800103e507ae0278cc104a2181c0e3875f064622cc4b9896f113222a40f0800103ee189c0f548058ec633440278cc1100a45246798953066e0cd418f876319a20a0c0068ceb009e33040e38d0306460bfc1808973195e342c44c8bbf232945263b18cd1001a33ac0278cc105f209346814953801a33ac0278cc112a6340c1808d0b0fea0df2681c76319a2013c66081dd238e22646538973057a464c68449538ec63344027880519811d8e0068ceb009e33041598cdd1a1218a48a488a512e6254c44c89571a120034675804f1982071c0ee830105f2342c67983330ec6341c87286070cd61a440f08435007e467a3b1c2730fea0dea0eec04f1982071c3b181dc85eb0bd444d4bc18c6647325dfc04f19822efc5e08d02a39f18e4377516d813a160a8a5c1d5229544468b6889c9a0718343038d031a0e01244ad911088c318e433e8461040147360308200a32719bc8c951cb8ce209fa8e4c66f0546025411351c780aa0a6c0e391c703ee172c2e881df235646f28e3c1c7114a229c4b98975113222c40ef85cd2379471602f853a91cf257447351c3838628ca8e0c1b5146546fe31686eea37b025414d8226a3270a743149192a377166c28451b5875610f41de51aba2b622628b8c1d50e9a0bca89bc1d50ea60bca47bc93311ed24fe3e58898900b093c64a474387c210822eac7f506fd078e1f1802a81870eac27a83ba801b33740278cc1038e078c061831f0baa0a0c4028cd1048a082c89b8d0522e21d0c8cd889912e622bc49f91b7001a025468482bb194d466e0278cc1038e46563b181e0a2e3013c6608245050607540e390df22e232bc684803b057607846538899012a25cc4578222900b33740f180c30baa0a0c0278cc1055e0ce46848cf304b22014383912b841634122eac31f03aa013c66085d52256080410586391a0a3424300870722e2334419c834119e633f412c8295100945c60ea804f1982071c122828b0cde0894459896f113a078401d90df195d44ae0ea801d05e52b3e04a91b68bab0c7c0ea8bc10bca0bb43a682011a1600440328061194e1754668833906820d248cd8cfd03620a4c0cf8ace8bab013c660860b038e0a241228095044622cc4b7889d03be0c2c0aa8cae8187078c0ea80c305e217942ea820085e30754178485783aa178c2f58201003a0bda2eac01d05dd030e66e81e3225607540278cc1038e2f041058d050c0245c4668824505e20bbc3a1874d0266050c0a0813d1a1632bc01d830b03ba226444d897312ea215c457893f117a003468482b9057606c46538095044e175400782d101862b4a006c66f0c4a00328b8cd0519ba078c8c8912b009e330415782ad1a121c1c8b88cf304b220128b8cd0519ba34243838ca703aa013c66082f105de17ac3a6813d047e342c657827306161cec8b88c94900b201444d82f505a546460ea802305dd44ae0ea82832256452e00d80230402179417b512b850607548958201003a) (q (ReplayFast.packedGroup 6 0x14d420c49878b361702285c0470a1525ee406877715d525d6247868912e710fc234890d120525c632691c68ba71da42e948ef875623ba1e2c4eb078925be338913092cf16dc88a41eb83aa07aa4afc1b9238125762a190e692ab16cc8e44951909a482a0f0c60d03c125160e491bc927b18148da446183a61182476c1cb22d116f60e890f085d7073417541f7839207da113c1cb044d088e0e5822287730eac1dc43bb87560eea1dec3ab0779077e0e381de83cb071c0f2446b8b5611aa27dc4e709f513de27384f68b5316a42de480f8b5a203a0d0c5af034120462d68810901b16b440648158b5a2052238c5ab08e111be2d5846e88d316ac234446d8b5611b2470c8ed11c1233e47688ce925324f44944885927a2212448c93d112121c64b78870925725d4495494192ea45e2478c97511e1226e4ba889a926725d44aa490992ce242228fc9710a3d232e4b888ca924b25ec492490592f62412493c987124d04de4c3813691b3261c46c48eb91d6257a498c8eb12a123e647588f8910724cc4414873926621ca497c95d132d221e4ae8886925b25cc8c3488192e622022ebc9450bad24ae4a085d68acb24bc2b2492992621592493c92b0ac9249649685648a3f249c28f48859252147a432c9250a3d04de4428136801f2194007486190c2003a0fcc627039207e28eac5a923a9490e3a6814105e543862a685a121c1204e2d688128ebf16d43af51a78b62469a8efc85123bd489625e922499fb075467e51d98b6a476257fc03d15fd2f060e88bc0a25b074c896515383aa454a211c1d10845103631c840ca237074c88d50ff8b6a43fa37ac1d30de90f361d683cc87a70eb41e9475589de1d521a7c1d3069d0516278814484030744100423983a608e22e3c5b10b8d170e2d885c28b8316c42e0450d89d61432283c4eb0a0d142e275850a88670ec421943cf875a0f3a1e8c3ad07a112062d984808b9316c42e443eb875e0faa120c1d3048108ee0e9823a847f074c11f423d83a608f2241c5b3090511fe2d9847e890b16cc24244878b66121a416c5b5105920962da8824905316d44144cc1809e330217bc1d505ed0bce0ea82f285df075417750df83aa437a0d7c5b7035d06a62db81a8835716dc0d548278b6a209a415c5b51055246e2a8891aa40b1ec4902515d8f0245728a6c1d3229943f62a890fca1e716dc87945c58b6215442e252418b62154c2e241b18b6e06c291fc3e10a7548f61ef84bf084148ee213843ea47300740ad52378852117291ac555109a48c633087a0a45b03845dfc187073206b62db81ac8ebf1e0c3af491f8b6e2efa3eac75b0fa9246e2d8922c920f16c42aa8853246113e62a084e70b321a241da923509f2247c48d893d12e2260448387d7032e111a91ac599032a064c3eb84471302242e49e890a8fab139c2cc836b0fa948ce90a898091530f6448a83fd111b223448247d58faa05444544897912e0fea918c4d30b9148be06a80db005548b62ce84c70b8548ae3da87b30bed23fe4b888fea45317dc1cb877b0f41489e3519226912723b444952118b3e48428efc59f23bd489e34b85f6a44b1b7488152238b62167c42885c4930b261c2d68985101d475e2d891d691b71eac2d683870eee203a402c80511b548863d5838723b927ee0df89faa3bf16c48ef512b8b6e0f7c25f912aa43f243447d51038b6e03cc881521d89ce13e2282c42708890f1628290e1078a1aea90dc5b10b8914262a78508a4330ed41fd4863801e24cc43152178c1e17da90ac93d123d24364c3890ca42718b43764acf83a62b3a908c85123c914262758508a1c313ac87042b789d60ada4b2c96712c9483e2d286a90ff548363bf864d0f41482e32c86a30e7148262d287faa40f1edc1ce92058b6a21043be88268a131dbc2845203909a1cf2875c5b721d548064268918a3ff169440051fd838228f28fdc4290b0547e63b585f6a3ef0d7c3ea51f58ada15bc1a851f388f203ea469c8d323e325ec46d51ef89ce0ed427b51ed8f4a23a2468c98711a147ae37091e6a3d30f64491c9871246147a8f3c7810f0617da8f2c5b109a615442e051e3931a244e4b38912a3c31aa4268845ca3bf13642e351dd85be43da8edc5b7073a43aa8ecc84523af167c2e251d58a8a12ac2de51d381c6441a8e8c4ef0b0547363d987fea393131424251c78cb217dc8ddc6970f6a1fea284c5a30a1146ce0729106a35f13ac8dd51a78b3a133c2e151a18b021ffa8cfc31b11ab25c446a488b92e2222a8cdc7a1232b1dfc3bd85f692f325ec4bc87d6a3271eec3dc85f6a2bb13bc3dc8754a29313ac8ae51338b6a1ef41ce882ca257038c240510989d6168428450e589d61422870c3bf0a09342e25c842908b1341e30786b89a0b109422f4d0389d6141249dc93d1275173e33887270b9d33f609e82ee99d716d41cf86db105533262cf87fe995f1b8437385f6994f211c3be85b50ece1db43d88825192b1b3c36985f6977f061406a81a8959f19dc11e496d926a255e4c3898492a71edc48cc5a50d52200247ec1870b6e43ac1a8816b05e523a62d687770726203a463c6610e7d0c8e2d8832291670f7c21048b18d821f52457c97b12f122a64be888909f5229648d87d512e225f244ec2df061d225e48c888d92f623f2444c9711235216e4bc880592f626223b1c91912f6) (ReplayFast.packedGroup 6 0x6c215bc54d056d4e2633a8432a4e31b2c1ec842724e22052917d369245d4e1e84583f720f54a661a9929906994e163078216a70707ec15f522fa45e444e9b481af035a05b48895381a3ce20aa9bfc0d701ba00aa9bec08100f600aa9bdd19323d7209c8f58828a6f3492410b412f810e04ba9bbc64526eb24c445153738afa115a9b8c18703594dbe2948537083d4db61f380df09014dae30090dd127e07da997c087265d4da60c1816b03554d9e17e831aa6cb4b7c1dc4145830605129b1c5a50d6a20029b0c64500e64d7e439894ea47b135c91e535da442201446d535b8306160a9acc47909c14d5e2469355884e11b29a9c0b31a654d461648d88a69f1aac400534d83d2479a9a5c22906994b162a892c4a6931edc1a8526f8afa20a2931c16d24c546d6250842707b246d2925c4a1084e492c93753478c8625344ca45c78b3a171a27cc4a109f13a2e2b1819a974f0be47454b1b974e1b2458d5345850244b413b51e98b5647a29a1c55109aa17222e3c4cf0b8d4d063d386890fad4cfe2a884d30b914cf61ec9254a67717ac35d53398866160a99bc2df070a0d7c81f53359252260290ac7bb10590c3e27d9215061d4cce865905b06023cda998d14f10f5227690a889ca65f199426b841ca65b14a490d532ba6564cbc9968f9b04ca35ca997c24504b609646bb532d849a093c6c4532ba6563bcc6a282531db94cae9958d4304be3b82995c249048e3522994c13902dd4c9e8028d9704a63ea291cc01124714c9602393238c3e07b2990c04911c525b62c78427112e1c3c9374631902625b42d444138b1e13ea202c413080a14ea317c6310c5e14ea98fc6ed05854c762c384faa5fb184497e531b839609140f05319849a09647d55111a222077a98bc1df06eb44441ba53158eee26164c285a8875316dc2da83a898cf0ed490e4c5ba4660ba262bc88912fa1f6260dc4c10b8d30266048c67181a0c0462b4c099836316c1838c0898370bf417c8c1aa62708a41a94231846217da90ad215119922761af889ca62314a40d5530f91b60e1c0b182df233f1ddc8cf898a91a7058c16f83870eee4884469831aa2cb459445e530d87be12f421052f5a5ea10624c2c9851269057e2d286a908ad05660af801502b14c2e951846ea61315543308418a60f1344095530580260222981c54124dd4c0604c802aa5ff120489052fd8c1e1ff297dc0f3090d4be63d287d4a5ef19f4157823ca2df19dc8b752f5808a238a979c3b10b054bc636d90fea5df1b6423f52ed8eb647da975c3b520ed197e31691928caf195c32f85f6a5d3185c973c6710bed47de3d391f6a5cb1ef41a842bb85761bc2971d155077115862b08444a5c308dc1a952df91f2228a96ed01f09ea3a1a96dc6e50dbe17da96cc61907a14b5e0a88896a5ab0fac29d52d392ee1f42968c0c715e94b3e2c7891524da13da966c90b131d4b2e3d38926a5931d6c0a8836b1d414b1e30e83cca58b1994269842093070cb4470c8e113054b0e216845ea5831ef441652bf87be11fa95ed0ef24561fea95dc55f08894ae615a9120a56f109c49352b58ef61d52959c6a909a21d02958c3d92415499e2c3853f093e0ed493352af81be00aa076c0e701da00aa2dec0610b794ab642087b125571df441252a98eee4982953c65d0bed4a9631088e2a547244c49c52a187be1382532c957121a1e94362880d0a3211ba370c6e70dc20e5a51ec6710d7527ee29a848692f7299451e897b13f54a7e2be8802a53b244c4c68812a537058c0ba52998ea6437a442c5ad02c61ddc442898f10194a5e23491e310194a5629c81aaa52716440a7875b09f54a462be845ea49b199c926528f80ae0222946c39d250d4a2e0449289803a0552943c7bd104d22564898894a50b48ac2c152838f4a2032940c42b0bed49fe2af880c930f152c4c3527d8696160a93dc187036149e60208088a4ef008c0aa5275a21e11ec2195273a41a496691587fe95eb0f642354af18c8624ae495894a95df01141e74aed8c2e1ae2566c42b0b0525ee57a8aef12f6122451e8a65247a2bb42458af103662b34071812ca47b021c0984afb8aa6214c2e44af595ea2be62a991a695ef154c42785c095e7443427b4ae9810e1554333923c92f7496457a84cf15de130c578842709aa2bb41ec8a3d0a92136457b855306462be42ca868915d249bc579859b243620bc4248afb0f4a1b144bd9271a3c611a2937c3b5243a10fc936c909123949ae2398582a4d30e7c9025267a43a192c49b85a8912f163c1da8897243947662a591d8911b11a4390886990d225a21fdc3fb111a10fa932c13b03512ba651e8ae902962992931c16b005549863d2880ea4bf06a40c383a282f705ec496525d8d121c8a92cca3d15ea0b94579854324b1496e364846ea4b30b9457985530646172457c882f10922bec53287a50faa2ba292bd0dd05ea0b6a8fed10d09f52bd657a91fd14c905160b58144a4ab248c48b52538c720802928c0c108d5493e43185d6a49b184c1e8524b8df611a2924c04b0c4207b2923c7b1104d49163d88824a417109c23451c980920f428e3c429090147063638391102546f62258582a36b1b1423451878cce10728bcc613079945a6450887d017d44c61ef8418a22b01040228506a1e3017429d50e78792340a575c3e10bed265e30b86190f42)))) (q (q (ReplayFast.packedGroup 6 0x170aa4ec4d7025d518e26185c30a4a14a4240857f0351319e2c78c66a2a309a48a853df906a4f7a9a0c595268129964188a64813715ac04d48978a82225a4cbc60f132d511ea319446a8030924a004b9997222e629fcc49927f147063bb91c089d305ac0d4413789d204daa4bc58729394ff630e9496a77716749dd443180ca4ff2074c43101d14a4e2a1929283c3071c0f0493d807224f2230c2af08c1531e3a885eb0bca1bc43a9882ca933152ca4c4af78b3e2bdaa62c7830f02464c64a8828a35b13ac8d654c389260f6423452758b06026e04d927492e7109c4b94975884e16544ba54c1830e16dc3db85a50b0552fe0c381a8a97b1eac9ef48a58eb6229427d52cd891e4b32a5dc54b0b36340aa59c3b10bda0ebc2f384c329661202a5cc553296f167490d54b5848209da85fd0bf20421c0486054b381ca1bbc23f54b18dde121aa57c1d71dc2099c9df4345868a160a0afc4b7075a0ec40af54ad921224e2a55c4c525dd529e24592eaa5df0ec41d792eea6130eb41d79308a94b5294a5385f6a953153c28354a7934e07044d554a5939217daa51c16f0a75528642392aaa93f4fdc35b86731049492e1ec85970a920ed40a6921d112e245c486924aa93b14fc2d4525d89524972898c4bd2261526e36186410e7152662cd8506a92f140c1e9432b87364a1a194c32b0ac60ca2953c655254d1f6e16794968fa71f4c2ac87daa92f1a2c3915407813219f4a03549589462d7aa49c6d70da217daa48c45122c1523e0dd8a4ea91b004400980fea9171d542fb54898d0617da8a2c055228944d60e4913483f707ec0345487a6ea190a606c74705d52f266068bd517b209645e44c0da90e301c12f8c0ca8ef00dca3b548784b60994621548590e62282a41c5e30d755206124941095fb10f457e547f836e27a2a3ec1bd153951ee15f86390dd951bea378ae0935f27244d781b7135551e601b808d28ef513c0f25475953a06ec5195473836651c60db8a52a8df070451d546d95be0ed456c54698b6a16dca34944928d7510457354698b6a16dc56a8b4528cf0e3459a54658cda089aa31c5b728c60e541c58ad6a8c716d42db8ae707122d52a30c1b71541517e1ca8b54a8bb2c2c06389fea8b719ac3485459961e20cc58a45678ae6159c9a7545782360b6aa2ac10300a201c2a29c43509b551461f684daa89f4cc405a544d8aea15cc2da85b7074a0e9c1148354a89721f405a544987260e1c56b54478b6a16dc5828ad1071a2c52a22c19301691476156851ca887014ca195441870a2d52a1fc1c315c150f61fc8644a87719bc11354398e0e189432254378a064c82a1ac055055250ce31481f6a81319bca0454318df24fdaa17c6a10bed50b64ec89f9036627a2a15c62703ed50a639786f2a84f026437a54258c8a508e49888aca843015c07b541f812a0a24a04d40905a1507608d94108a3b16cc2db80990633018407f43178632147418b541b81320ab411e541980720ee48aa80b6a82f0914a0ac03121b9504e033806109014546303940f22a21a429bbc62526ed5046048940aa6ef18049bb940e857719c431c872b08f20aeaa07c03721b950362059160a81719bc14582d528134594113540580aa5012a03c2b504791a5616a8695017150163139145851e0b548a281f6a807172c2e8869090eb23e443a540181220a1411353ff8d9620429fec539104a209c9fdc639057208025cccb99172a124c5d04b91894a2e429fcc48f092a2e4a5c8c49909562e425ccc48d093e2e629fbc6710d6d4fd609384e4a7e7153c2d1876f1a054fc636a83e508fd4fbe2d08429096e1a941e4c3c908ad03a6074910aa50b169494244118822184c02283d2a7db183c30b87a0a7d7151424985a8a7d304ec04b802aa7cf15149f2c58b0b514f8e52590e114994f86030939ca7bf126436293dd101a144c28c85a9254611a29eec98d131e244c49d84690a2216a29edc6c5236a1ddc94e53d99b123bcc1349000a7af0a0411d53d5808a184c20883d0a7a719dc30d82710d754f464b28938a79f168c2d288e2a79b186430e87fca7970fcc5ca53c99e0609946cc53c79e0209946cb53c5a78a3c646d7825b1ffd4f169e28d9104b235429e2c26504be3bea9e1c6d909ba1d029e0c5a50d5e2002770d3c11dc235dc1288d489dc3095c77053c19b623c6c1278fbca77f4efc12982651dd14efe6bf824d1aa54ece00993b2a77b00ec01f80371a694eee25a85c0a7733c5c6d6825b1ff93b861348ee0a76319c430d93b103d903f62d1877301fa340a9dbc921119e0c429dac3011d913d0e7818d5904c63d0a786c67d04753b7e76f8f0d04a2093c6d04f0d9e1a095c6a34edf9f623b7c1348d74a767008c0ae53b1802e00648f353af8b2e02cc0cd45bd8c7216f29d6c59b0a96486a518c1c314614eae2d186a30ee61fea986c66526194ea62c485a8a74f162425285a8a74b162424f85a881df03bc074802aa7471d0423c8738a74307440e78216a73f176c378539d84021e0c31c882ca737132435487408ca3194436b873ea59b109c3628445259a20329cccd03272a439299cc0f326714e5e8728d03027a4e560248154a72715b42b78352a723135c3328420a71f135c8b0538d83ba08029c5d0f3271606c44b3857f07ce12029c5c53702da1204218802a890b121424185370afe) (q (ReplayFast.packedGroup 6 0xeac45388ab11e2250443983b9014601cab01c01500260ce4137823f0bd60bdab00c02f0bf610f4affc3f7077157f61a086f4abf709c4a7a55f985de0bc400e85e5040157de08095ab16be12bc5c255f582a20d9c69955f389b22beaaf8c5531092486aaf7c681047957b65c1883516fd57ae5898837162157a65a088371685559e6539566abcf2e044198b82abcb2d8c4198b64a1cf1dc42a790e683f7021c0fd54dd891e537204dc57f0135265e2aa8996a63b14fc98e4c678a82319aa83c18309d1452e340950690af0aac1a0914b10ae09024b6c49512d925c6426897091df00e44775271891649c296bc54125ad22a624588a891fb55ac47e54bd906a52f2925c48f249527ee4fd882aabc7194c3d055e18ede4382aefc74d0ee9577650c88351429576e1a8835505620e9aaecc7370e62116aaebc6532bab0f8420c55178aaa1984a8b87a0aba70e6c96055d18db65282ae7d1d5149557361318d48ab97185c3ba55c98f4a1f5a900c7b72401571e69181171c31571627884ef05e5570e42395c18efa56fe33187a0ab7b08d405055bbab762e3c41b8b8cab7720d44198b8aab7320cc52b55b787ca1202ac9d10f0ddd55eeac9957b16c1564e2559592ab6b1a2c3eb55af8a9e442259ac53f2b5d0e261c48b34ab6710b405052f389da4bcaad8c2531f5556be3ab931cab5b453ca0755abab56282c2588b60ab5712b42558a14ab530394ad3c4b92b4b10a424155a38d6a200a94fc45b08ba140c94f55a18d821f5a47ac88711e947ee2d991faab3f0f9431f559d91e2252a259c42909664afaacdc39b23d556662d993f123a317dc88b91d0a3c316948f0557b895655eaacbc361169d56569bf8128ab2712645ad5591836e26a2ac7c35906ee4ebc4bd529d8d8a4a7490554f98b1253e2a70c4a529c156368ae8c94ab17244447f9562ab130d844bd55878d8a2a62ac2c14d09f5560e0a68b28ab03005c0138154aad3021cab4455d894246d4362842707b2244494b855d0a3d55fe872850d0a9a4582a62d4c5104d55f625584a516b155ee2498b76aaf318644715577828e05d2a20d46728822d12abac13d2ae7011c0ae53fd80924ff2ab8c525090155be2d286b52a9155b611482beaad707540e9834caad3132c098556790861ec4907556581ca1b744aa53ef8b6610a49f793f1222e160c9b69196aac70f6424583fcaac306dc54b555f8c32185c68155178a6a149c3329516a38f12e48e3555d87122c52aadc1b7152955662f186b88343059c0d048e191c21f5aaabc93b27d5496e1ec925aaaab0f2c22c48a58b2222928e2c0632389554e2688130aaa3212c99f554f899e0b92aa6c56b2201552e268845a925324a446f5549885212e422e55478b3a13342e15525887e54943e84c1b98361b64260856b0ada11fc29a8824a563122c9585545877e1072aa1c4b50b85550626a82e48d0710ac11b8682aa7f11d429d553d8b2a1f5c2af843e92ff25944bf553b89ae1d02a9cc22904f5519e1c99466aa6f366467381031c4154d630c83cca5a3263448992d0aa670f7c25d85512576106430e9529100554c64fe887aa433128490c552f8aa212ec2e0552ba2c254ac1e8552d86a64d3e3408432922b124448a52d18946109c96852f187364bc28d7c54b235d078e1d781e290a321449a7552b8c3209e2434c4a9059a21a295dc4bb07be154497a92baaa5318643078418aa4f21e44374c1b9096306aa92c3b30eae52eaa91c4c305c922960a788a4aa430914790551f8f4a1e9c5aa551d884e01e2112d13500a60892a8dc863115554663b986b11005225624780cb03422254a6e5517810e1082a8ac91312391456213890d124e145490551f7826211e40944983930647daa89c27b0e6a04c2a7ec20107ca18e424354b18bb253f298fc1d1263d31762f383af0bda0ec4a5840f580ae03d25fecc1d17fa0bfc62e52a580964a92a88c6770481159628f8564aa1f4f341e6550d856244b2a85c04729e9542634682cf015e364aa83c09f048154161f191aca677177499d5503a29a160aa80c677047d111e0e781d304ed110e2218557088d53fe33b86b6a9fb178c35b54fb8e961f0a969c3e300fe107a0c0c7a703024b4a291c5230b0516be2ee85eb0d6d06062d78180a9f3109c24686cb27ba204a9aac6cb01924d52a7bc677047553d630d81eca9e7039489152af81b24abaa78c0e5025953be1178352a9db3f0c7d582591ddd53ae0728482a9d316cc1ef91aca9cf08a416054e581320b1a10dc21b1f55538e34d85f6a7874f0c39c54e1891a2dda950c41f254210724c2c7a51309537e30c932095e7127c1da8af30b51288624f8a20878b15341e248698d9253744348722a4bb12a436494dd10d24972a6ec6c926a94aee2a884bb116515662ac92baa63f17a40e985ef263d536e11f85db03d953663468722a9af535c8188733206d535e39b8735205553566f583011b4d4ede9db8412a9a7365c27a8d30a9a3534413182491f95534680c82571f3d07ee06e83e303f528ae7fd900509ea39e220dc4210836184c47143259faa416c19290888d0f12a4252848f145501e6273858f124901de03b800100f10ede2508687076e10fa965c81323c64d520c0c1812595533e1cc90eaa65b06b40d7856f265953363c082f2a997154425d85c2a99306bc0d685290ade) (ReplayFast.packedGroup 6 0x15040ba8c6694e304446524a6f94de29c41da8a7488d70f641da84272ac6487c2354a7994f20eb49f952738cc61ce253cc54f24e5290652081c114f15b96356873ca7d73a8c0b98cfa832b065c0ca8d38a6174fac1ec930aadc71b14b2556e18cc61d02a7cc39129f15b7e0d4857f22555b764c6891325615b6e3b787fe8787108420e83c303c55b6623a86f2adaf004c0f64c1b9096306ab6ac4d905c943a60b190e8ada7240c2225335a66a4d02b68c0f3177d5b3e3d296cd8eee0e4493856cb8a824b3a218c43101e3219c078535b89e24d6a97ad2f52cf520163bb87ab2442201440a50f5a1ea0d5a238c6cb08e14cee3a690dea31f1ecc8c7933aa517010494555ff806657fa44ec75b11395b26265845c8cbf1df4a1f865f104d5b1e2b695f0ad8b1cb4b3a56c39eae384c14d8f9a91530ed445456c18af24aaa1e7c049079d49ce9f9876f0b464f349394763837e28420bac76302e95afe365969a913b053c44e9292ad7b1da464a56bb8ada486aa53c3ed2a6a529ab5cc60f0e4e1ae29e5c43927955ade19882f0a84b033444188aa8187189c1fb80330c0a3c6c89a868d284900f601e80c2ad6b189c7e356b3808a4b62b58c7a10ef60bcab57c5eb0ee95ab6ace8648ad5717ac35f56a987da0222b53c757272d42c668483f721614b7e96f81e0ad375a6c6334a45837e2912b52d2630a7511be1ec849708dd5a8e3d59314870b0e145a856a1a7d61b2c49a890d12ae49fe93f94c2ad3f169435a9488a43b053490e569d8b4613ac284876f27e61fec024895b25b15a6e48b890d25615a6642496978efa4a1ab4ac3d910c95a4e41793acab77476c1ce87bd0a7256ec0d6527d830e160a1a4c34924f95a4695387a0ab0b164cac2526f8efa4a324fdd26f13f55a3e1cc927aad1b199cb3d568b8d96205248ac597015a2452b44c77d10924a32b43c5a30b055a161318cf68dc31b8495656838ed21dc4657467b8cf610cab40c6130f4159fe2ec862d0eea1e82b3ed67d2c1e0adab3ec57f0ade132c1e18458acf71554210564388f21bcaaffc5ff2bfd450e0c387bd073a0d4a89cc6290cde0a74b2149458f96456c89c85d112893f1e8a181f69a33346486a83f7217933467e383f719a159e60198c92acef183c35b44578b420efc22b56758aa61722b39c39f01e620b42be8581090e14dc0d85671942620cc50c566fa65659b613b897aacd703b41589368acd3453433b916d047d599e0ea81d306ad599627782f6acc7365408a8ce2acc3365c08a8ce4acbf455405e565d82160414645565b87ee5062b2cc2571db955662ec9558acaf328c08a8d1c96072c145688385160559562a783d2aca706140d456518c5a19c4a5254ef8056465ca77564fab3a191ab26c60704d2503ab25c90d12ae482c28cc5191019550e2ce9542ab6b16641b695b4ac9301040ae564790b64d02b22c6c127510cb63d3836502fe0cb2882c18722092b3656685f6a20b0e6488255bba4ea20b24c1c7a705be0d7c4c15495a3ce4912a44c7b706ee20021bdc7bd0f620deaa3ec2d3117e27f4a1a518da31a2512a1fc77d10554efe40e82bd0de5497e27684ef0aee15e4a445049ab762e145c48831170d3c3e30983d2886f10dc1fa83b89d4310241e64e9184861aea72dc4670e122dda727c6ad08b524b692f83a691f3525450948f5836a2a52430c86111ea51f44f448f5836a06dc509486194be50fc4fc41c791ea071c430830705f23a4247ac8f511f23c7c1818f0491f30bec1848f0e91eb393c72882fd1cb521860e38e8906023a820e3c30b060a0bfc82440a99dc24efc13582551a85029e380945a801f0c2c27a81c70c120eac05381e50152003c43088f9110e2bfc05981528153029405488f502a5029e27a83ab1132227c450892d110e23dc0a980a715fd5216019948500e5590e0fb8005044d59062c081b0ac7f13542a885c0ac7b060c0d443fb8e060fea28bc689084e166436287a50b5a0f648da9297121e145c48288af124a11140c887d6a8c7130ca31563b94a6070c4ec48f591ea0ef2b1cc7b124ea2092950d63125421392b1bd6372c72397417d8f10ac730c1417c8e92ac6f3c8475182ff209558d667d83f720fd58ce1f0841eac6315542a984e4a1af1c1c38990d6a53b123c94e4aaf8b0e16242c68aaea90b52140f0562f81320902b16c05b040158ae1ce8187250e43fc29c9407036158a604c8238ac4f589c81887052051589e386870721895896228827ca7571d3417851f98b464eac8fc87faac470144017810300e53c6e2ff9135077223c4453426784ce3c6aa72c23b29ca08fa9f0c1870f7a44cca038352a73b4e749f0816d0361588633f823eac3f1b643d894a0ac3b52a43ba561b84de0ce4b0182f70046536aae6c43d27b3023405c53bd80aa0a3c0fb4e55a77a3954695803d1a99395601a80391ca9099e13393d904b2096c6d853d984ce364c13293d884cf099c134825d1b113c6e78d95cd1a8a09ac9ec55cd84c2573278dcefd1aa6097c78d40f183ba4b52010c021003e007400880f126fe1372b0cc7b10b3e21143ff56178eee0c72b0ac67f0475584ea498738ac23168c3d887faac1f04ec0aa560d89d613bc3ba546381c6518c2b5856f0902582e29b81a8ac13204c8f18470ac0f1ef4412560594fe2cac0db8ad280eb01d40a783ba8147))) (q (ReplayFast.packedGroup 6 0x30dc2e18193007a02fc61a843525cf0114abc4bed97da2bfc080973d048600ec55e8c390c020c2c0f288a110fa2f3c046944495ff5cf4121803b157a30e4300830b03ca2bfc61a92e7183e2af461c85c1008a228c498973d03ae13ac614973907a60fb42058f0f0e3a30dab9cc61904f54b9e10485c09e1f180461ec6270c892bfeb9e824300762af461c86010616079445088f7113e221c27784eb09e213d457f8a11179e02b40a981352e752af610a85c0807b13d457f803d093e2af22e0cc29176a00c4ba0889911461f2c49885c1186e3c3c61e9443183e082c61c860107f250e2787cbb50b8230dc0189741114624c4787974518713c3e5da85c1186e04940189741114221cc275862d2e964b9c0e88017183e014c03983ed07ea3c3c61a45c1976a00c4ba0889b117a5d34ba18c390b822fb408697392e7a090cba3c28f05a117065da974d2e8630e4ba3872d0c5a0fb40189741114221cc43e85c12e7a090c0eb84790416138c26d8c1f020210d40298bcf04f602fc03881c1138a4b9aba3cbb52e9a5d0cba38c38ae9b2ed40189741114221ccb9e81d72e6a2fb45e7827b022e01cc0298c1f2e9e0aec61c8bb52e8f5d1c61e45c1976a00c40eb8c292e82228443985c12e9a30e4ba1973517da085cba7cc292e7a090c0eb8bcf04f60aec61e870726ed5d0eb9e81d72e8609eaba6cc292e8e30f4316974b25ce07543ca8c2d187e0c044da574bae7a5d260eb827aae8f00c4ba088990f96510cb9cc20b183d510e14894428b8300c4ba088a3126215a42908c370b825ce4ba2c71d07f21922ba1c4eb07da0fdc61a84512a695d06b9e824321ba182c3008c3f0f2a30e2b9fc62d25cd592627584f12c913c6e1fb8f1aae7b30a44bd825b179d5cee1798c2cae731e6c61c52e789de13b430792e6ae6f19c4378573580a20434039572d8fea5cb2291c5210a455cce4558883019d5cc61238db0ae5f5cbcb988d7304aa3622b98c26b04ae3e6ab97cd931f4a094c8004ee9ae5e096c13182491dd15cbeb978d53048a35fab97c24b04ba350ab96c6172c195cae2ec85db0ddd2e5625684b1172947be2a091ee97272e4c25484a5143d2e4e50d84b117255ca62b5847eae4f2d8c1da8b80a3971bbc0fa91caae4b0fb496c5723868a509ab90c59d0b3e4fda1a2c34706895c4e017811900e55c465298a13037e2a72a69d4d31b195a06b40902d0e1e40cab40c6fd0e0640aa972c18725c94b1e1e692c72d015bb696d92acad73130457d567987ee0eea1bac37503c9566e3de959a801f00ec00753e1873a4f8278dc0331e354976166925c92db0f644b64a5b807e296aa2ac02f28a9048e091971094f3213453c4805870e201290ec5432439559e0af9566886f181421b55fd84b6503a86bc71b21ad26f62c489bc877b18341de4a45849629128b7c27122dd536eb0194daabdf1df4b7655858ce25ae2a99c06b2cf1545e2a19584807b182401e54b3856657f262ecc5d137152aea5989b8813715dc04d534f813e4d3aa32c09f2bdd439e2d090e6a5df4bbc4dc5391a95626e20afc15f13714d96164897aa607135ca8b455d8b5a1572976c59f2a654a7e2d1929e8a2b16ac28a525d819249724b6c54112d921a60648868a2a7163c9814ac38b224bb2433c087272121462cf8850877b00fc1de43a987520804032886694b718349b281e0948b0a2404a946494630cec0a191529407280c5178a5b037e2b0a501ca0313b6070c51c4a03838a5c4a4ebca3114065c844eb4a31946229145414a3194625c860e281c113c55c7e17f83031e8d4b7696e903ca96f137ca5b84e2ae3b0384b14571b8a5e06a2b8cc5b70b0614bc0d556af8bb65aba516c48d14595c5e0e98013004a02648895715ac5208e40c281acae2728bc0e089f2ae23048408a8d8ea8eb35746ca82a91a39509e15a9426928f064c4a3546fa8de51cca3a546fa8de297ab39c6eb2ce5532626794c8ae1f14fc3ea52f39a6634c412c8d2a8883168c979418fa26614e48ed4079a562243c4828597084e16ac1da969b00f2063c220569987365a629eec77d108e581a289c589084e4f74b25880d126a144c2d4570d8aaa107a9efc589084e1e949ef527f8eee49fab85c6c50eee203293fc6c524fd5c262d094a893a71df419549d193a220cc4e945078efa211c94640298b460eb400c802902aa141ab83d3a725464ac299ac7a70b56109c99a54af9f86401c12590969c9f1344727445789921ab422b49c19382267a579d499264a52ea4e0c9a7037e26aa4dec53f15e526e64dc85e6815352bc05445f5822e52022f6c3652681179e2f685f10bea179c2ef94a4937716043fd49b9937a154c4d389ab137226ec0df970693735bfc4e089a7135600a400c8157137206fc4cf49b9886a05342f685df2be60c8c35b89cd13a2123c344924b1d6613544dc5707a34e267ab82d5f314215c0e4818917087e13de3e484f6ab170ed42a1969b256205ccac5530989a64c22aa3c5532a8d5c063be884719d55bfe1d6801900520554a4c52f38f6e16dc0c392f2adfb20cc9ae56fb810604c2b7cc67728355bde5bd86c916295bd62d191bb1a060eb42fb56f38b46340ab78c59d0b81538e35394e2addf167c2e056ed8aa621243d056eb87b20ed44ba56e98c3e577aa6dc26f0672536ab73c66d2801487e2b5848682eb) (q (ReplayFast.packedGroup 6 0x53b6067888311854c66a7693192a42401a98cd3192efb091c781447f875e0ec423f89b8ae631e543fe572fac422002a8ec2130251193e36b864f0e7d524eb3d92e708314f263b585f69a9736a46c582591a9547be2c791eea64f1cf431687408ed7168c3d9876b0ffd310e1d7977d137130c661893c904b2097c6ac4c319b6e3c8412d900698571b744dc949297b316aca8e4bd5a64e2f546da82491f812f5612f82471b052f465e88c4317aa094c6154bd197b230c412f8bd097b309241238bd89f7b5cbcbc18fbd04925cc27ded7831f7a097c6bf578384c2098c1258d76af030a3c7a6568789d65a1abbfc04302515df62628480aef703b4889444389420ed42214ee9906a4e9a6b9cee91ae55de604e81a8aeef168c2865775aeea092412b8e80aeeb34c41258d3aadaf08ec11c85db2dad5966122825b1b0946fe7818fab049e366277ec6710e4e46fa6b9cefd1ae609a4b2c4d739a8a09446b957739ab23c0c1248eeeaee301040aa576f8c9a0e5abb6c7670eda198cb09576b85e20bbc2f58023047d5da62139152aecf049408695c69e873d0c12e825b1bc94b5600e813f25a95d9637387832ba55d8e379972b2575462e41a918aac8f20c4b2356a3a75a05728c5c53f2d4544de2f2918a869b0d3489b8352aec31edcad1c5a52b455d7e3be8826aebb1df43088826aeb716842a78d02aeb3132c35a845aaeaf154c2e1564791b60d94b235755a3e20cb2653cca724615d4e3d888411001540e3de83569dfb3ba477e8fa5049e364a581c23d28ca08ec0c58582869f0d3ca81438996060e241c1838f15ad0e261c48ad4a46315543be884724615d46a5d91c9235d4b961ce92e4ae9f0ad402b8479024e5d2aa2dc6fb28b55d36302803907715d2e04c80f8844f19bc14e8226a9071764a415745853a0892ba1c1c100e1556eaad8ad897572e741da8baaae8316d42d986f2ae7b1d9c3aa56458b4a1172112c02f044958eeb0687a0abd757ac587548b83a652cca4556018b4247eaa98c59f299553ae2a7853aa2cf14ec02fc05f22cd4dee2d28458a68326e4378937b0dd945968b282d49dc3130ca754c55906e315213cc2791dc225ea99bc2ad02514a269cc8158879315f42b683c8a0831ee43dd8caf27013f1e2a593989f5b07440e982c09e0b1ee43dd8c95270133ae008928898ab1294b229340913b189c3008fc68c23184452396c70c2222747d649298d122e1244ec1c1167d18462b695f10c2120661c18a3e8c235804b9e87bd0f720bc43d8837d1f5a54c42c087a30ada184440c933718aa294c570889d035624a45be4c55a66e20bc0e0970f147629440d589298a9e05ac3c893988c231ef43dc82f11f5a54c4b0083650f620df4b9e82df18a631543be817f0b321eec3d1856d100e412ca378611038220dc2dd963b14aa410c67584d1098a28fc5268a4f0706109c49491dc8c230b7c1b2904b13922714529814b113a3a245be854f0c224a9c3d085f7208a140c3118f05208258cc67483f716bd5cf67d68a432d8e0704595573ba75a0562b9cc1510296294293bc01324ed50b6a1681bf036a28eab80c2df167d59962a78610ac031ef42b696012be22d3a308c6110ee21e82b00cfad03821ef452455a1ab4216a29a3c91b15293eb67d68a329e0b083c7828fe90c021c6c9a3883c9f5b15b4af88a9d14fe54c43de8a8f06be26ac4d487b106fa1df43dc87bb28de2a1c17882df113a4a9c54d854f2c02412c3d088370ee22a7cb808c951f5a29b2b00c8190f225802b12c14f153558062c0856d03564da42949398aa631ec4a988aa0aaf306d450b4fada08e3fa414582971f59184630986111a0555ce0d98ae4aa6354c43d88a56aa6307043d896c7170d51163ab830ea877153c0ac540980aa189c1478fc6a70b18dc1f552e990924eb290bc5bd1ef9462630d93849f5b388cb178fac9d4313c4b324c638d12299a61fc2b12c5130ee3098ea09873047c16a4c3784c6318a61ac6050d2130be3ca87fe985b046c05f46918e0219ac21e869089db074c27784ed0cee485a614d53115792fc6159826f17e1307e14791829807006c37a4bf186663c325e7c5fb0d212ed623c872f277d2bf630581e4940b13bc27692e893b723ac3664947806a251a2e0c28b2811056e145943a807b00f4601820f007a300c108803d180617045da8c2918722f3c08b8afd048609d461d85fb0e26056c61a83f72c0210f447b8959129e500c322415b807a300c2bb84eb09e215a4952915f009611740ad84c909962fc44ed8a05029e284257ecc39007a300c2e08bb50a5614849248c35083e0fdc57e972d2a1630fc60f8bf095fb30d45e78c290aee15a461d845f04c62bf260fcbb5007a300c9248c3507ee13ac27a8b5c97db56743224affa8860a448c145c18af615e427784f10b820bcc1aa45c1807a300c2e0820f1769170661784ef09e20bdc616803d180613ac2e082fb2ae62fc22e0c06b007a300c275852b0a42170457f92a522be4924b12842095ff30e4035852b0a4230d420f83f71645170601e8211180500f601e8bf12c92170255ec627277900f601e8c3f00762af461c86010b825cf40eb9741114624c41048c29183e189c13b972d231230ea01ec03b157a30e430085c12e7a090c0eb84eb0ad2148418581e5114221f447b8aff02022fb40938bcf04f6) (ReplayFast.packedGroup 6 0x28fc5238a590b32154c3bb83910f4a49844c488af0fae0ba434287570eb629442cd9399224a4da452a86892e422932c12c3f91ff92c668878b18b0471c1c7a25821a136485e90b8e36b03f335c7fe83f51ff5310e7fb82ff1e051ebe4dc80e318863172110c7af04420cbac0ec7a52b6905a60f881690639606e2c9859716d1195e34f90ed0cae58cac0cc3b3243954860fe9520b02f135420c5815a85e116ac09c4b5085243f2289c48d0a25601629498048d071f04341448581e61212a2dc5fb28b559e62ff9678a5f70ebc97d57d58f7a5f52c03c03123455d3621e974cae7b1decb9e521d8b26487221bc033086d57f630095fc813715c404d57a38da61b3c36c89b90bed587e95686cf0da6587c4dc8396814700bc05154a7886a529ab1cc5b52c7149fe41a927eaca3183cb28547d851e51f203cc48b00f15c1e2a29706a31f463c3fe566b83a659aa452c5431149145e4188516ab773a6c0c98dae9953041c65453278e264242579d24915e54af61cf9040a41f061cadd446f8d9611ba8abc4d122ad258e21389628793168c26886a9241e0f2499387b325794bee2ef85f125f55e5e1cf86db01c220aa8f5c3af07625e8a820d04123d546ee3b785090b4621348dd87b72f2e1fea64ac8470efa19643b48c952f4d5c86a5d82e50b3613ac2d88449068a160c19b827cadff214c9d656bd8c225742b08d19715992bd6043918692f321243be855327da5c823afd3f3075a14243b785a30a9e1df490292ad0f622104b0896650f421ffc338875f12f25cf4ac085f692f30cc467e47718efa211cbd395c30cb25af223fc9b9098a11fa32cc54f0ee219643d0496389162bd2446c721111a258c2af8978abab32bcae955578a12213cb7f9806856f5bfc15b50fd873203ccaab8480856f0adcac0855321fa131c1df90e10ed21e3caea8accb0234fcc1d685090ede168c8dd979724e5603e8ae8caeb01b1b64a504acd89d6439c2d09117159955162649544af6718dc29d400d8a9e13ac3db85a30ede160c9cb97b306ae43d41bb800cadbb1b2cb6e93feb01713acaaf917eb0131424c03d5812ff714243b785a309d616dc0c387b72ff61ffc3fd837722fa5e5c1e258058a72082c3d05803a7ae09e2c00c0a912f55ffe24089b8affb1e6c10b450ba492142abfdc5b7030e1edcb4e55458cc25512b15c5a101c2035c1cc8c4324f643cc0b697fb00564454b1557fb83a2074c15f54b58d4252d2aebc4cb2bad564e2db80e30972471cad286372b255fe68be86b8afef14a40d457f5af96170a235c541091611aabf9c6c52d354dfe4dc937ea56f16ac95b57f18efe1deca7152fb98560ec497d89b8afdf15ec0d8563d8a5214e43d051318aaa44c2aa6d35d1681442e094910b01024df4931963c9a1716946855281a45a51ba1e0d42f08b611741e09280aa5f5534a975313830e0e6498957eda7fe2f644c457eb9106033262dcc5b09f55fa675c8ec70e1a3a1aa9dc6652a7550be359942e912f0f642458896af4b1254bd24783a51a59043c19120afcf186420e57e5810a085abf1c0572e955f8687982f2afbf0e7cbee936913725deabeec39f2ce603cc29c81aeafb75e0c8035245a48a1a7c8f35641873a43fa415c82b105214e4b2057d9873e0b12bebd28d073a14e493d57d5873a061c1ab57798dea509cbbc57d3908e5f463be97cfa51a51babe2c5e52f8932be37589b9195d5f368c992aaaf9715bc0d457c99d0e33f47fb57c78aaa1e82be2c5eb0de15f0e35a9208ab4f038cad351c781c6471abe0c4cf2de15efe191946eaf7b25dc3eb4ee190921bac770857d2555196e353865b0e815eee364846f819211ba034c0db00d117b61ce93708a2b123c2f686c90a295ee607991068a2b14544bb575589aa2d723b1c76314a12e6e252849f17352e96baa898896370f8437b4b19a64e1bda58bcb1b16322e943638b16975b130cb3a4b1b96362eb228bc48f0a2d2c6636586c516315ede3be97b5a7da527aa7cc77729f15ece2be857f06a15ec62b5857d0ffd5ebe3bb855aa98b1c147ff4f059e0a53124bfd5b512fe1f6aad0c58b0f4e0d7cad057ad8ada15f422c57ab909a4acabd4c1c114a15e9e30894a0af4b032c92d55bd906a470206bc42d0316035cade576186ee5d828f0c4d123c15e8e24389b8aedf1a84116827ca3c31aa442691e10e82483c215976eaf431df4416562b81c24c1aaabc53724f55496b159142a6cf407c1fb8ce6a52f555c4c748d5a69e0d123e8c7a50eee059c1c988e91312262c45788d50fa24d9c3eb455ba52e156c44252df8d8a1e942ca8689084e592c48189772a490ef696f83bca4fb16dc17982ef2b8a1d4c93e5739ab06290ab12d7392c4a28cabcfcb1f165e0d9453f579d872e1ff2242c3990dba1212adcca592b72294aaf3d5e716f9255636c8954ac17038c262812c92ab038c262848312aa15fcb05579b8ade0d529e3d79b278e096412d8db4a78f4f1c802579b9e3e3c0412f8d56af3339341848f00a92b5634a4a57978d461aa49f99195009248d496c5795a9ea4c8c3fe5793851e44ec55e536180a6189c9b057918bfa5022bc7c7b706a9310e1d88c42af1b3e8c6c882531ffd5e2e7fd8d8d04a63e7abc4c6d70daa03fabc3c24904be3eeabc2d4431e995e0ebc18fc304be3612bc1c249048e36daa90cc2b0581))))) (q (q (q (ReplayFast.packedGroup 6 0x2b94571848909862b6459c8adcaaaf235412188532aae553ca31922d293a1af459e86f32125555e429818704862bcc2cd84eb0b624be487397f904cd23564ba880e87df0fbc46a800d2a47090c1bf54e98f4a2292407c1b315cd0fbe006824306f20dfc22b814b25522e244e48b3f0eee06cc570971107de60245be8159245a2c3c1c88ea906660cc473a8e93101e3b241808e5d04063a1c445c2851cd5203e2c987570fea545c7618257101d0fbe006845725522e2459f81b315c25c440b187770b5a090c1bf83790fd61fc44268b850f3a1e6c3c594e916fa139c2a1922d161e47044c4898b0c96222c28f921d12ba0f5c1d9806b07de107c5af54e983662b840c385b70eee1edc27585092d0e4e642128139299e14ec58783d707221b1c0d480c101c658245ba52a984860c8c1bf4aeb83662baa745c5dd2d5525fe1c892a888af115c529480f922e24844ab88931d16203a22bca59001a25fc19184569aa7354c1808da09c9f19d495f44579c9e090c1bf92f92be6154c22b8a42a5f3090c97c94e89c9f154c8d38e4e92ff29644bf800ca9d3480435e8db1293b5274345868d16dd52765c5868f16d94be6aa38853240236da4bfc2431476290c4bf8a5102b258941918a5706fe4be4751854110a6292c52a891b0d16449635e8e9c92ff166ca4e8a5705ca44942448a5512fe276457c84c3149a4b7c527497f8f4a25fc36386c5147e293c0798bbf2e415276aab9720a4c335241808d9aa46f2d841da8b6ca40302ac0598a0ca20745f435d4c53a64a3c82006c00d0366294c1918c529c9f06d44ec4c53801a290c52c91030aa6115c0da8e4f2be6285c99f8c52a2af57cc4ec51038aa6214c22b4fc7abe6285a727d5f3140d314eaa391ed13124eb4af9864b1422282c506875b23dd1f460a88c6688af295c5238a550b321f440da868913b2469c526400d88ae003446ac323165500364bd84571f8e052c1918ae118a62e244e48b3f26ba2d3c1bb9105161e00340ac8b7d24023a8c5c287910d8e4704bb08e9f13122dac379864b15d2319c5af400da20a0ddc0c387b70b6e13ac2d1854f0a124fcc3b7800d30124e649cb80492ec243ec3c5816b06aa4b64a7488d498a7115c1919710967b2cf436386c516152cf65bb86cb16212bae0df89f88abb0534751447192ae5c2a22bcfc712f615745c38b2b15c22e2422b8b6b15d65c4459f87a5114a2df42a7859926ba2d3c9168b0f07224aa44c4898d115e244c3eb8689170a219c574949d07ae2dd4060842708e12bae22b8b6b16562e1c5c48b5f037e284c59f854902961e949ae8b4f245a2c3c1c896cd25522dd44c580e311164a6c035812888af2cac5c38b890f4a22945be854f1392271422b90e1077e1da40df8a130996575cc0a44579712115c5958b870f4a22945be85a109d62d7c0df8a13167e2e145c4935d169e061c916959316ea203624a855a88af2cac5c387a5114a2df4873854f1392271440690e1077e198426484570ed210642158aea901b1ab45958b870f4a22945be85a1139227145af81bf142613447279157246e11741e58b75084a498c1ec8b3f0eee4d745a7922d21d652fc5878381018249822aec55d15a62b9457387a5114a2b7c0df89f9101a2b6cb7f8ae325be548c56e4b1782724e62406cad3037e27e43d288a52a9e2b7a2aec5530aba2cbc59885990f4a06fc5009463234e57cc5938b25165a123c36286892c965ef22adc5490eee156a2aec553029625d42ae8159101a2e040df8a1728c6469caf98b7916de2e2c24786c524962d8c26a8e991d6a0df491686f2901b25d43d288a502b2052c2a98b3d26ba2d340df8a1128c6469caf9922d16e62da45bf86f3162e123c28b97551d6915764ba880d0aa62d0c0b18777037e285ca3191a72be655045bc8b6f17162d8c2a4855c901b25d43d285990b3606fc89282b718a65ebc8948a07141a1ddc34492df0fae283c4bb84bb12ae20348e086c3220627fabd7d7af14162d64a318b5b25bf123c96f57af8f4a1664bd79463140e28349ae868914121f5c4bb8957255247041c089ff01e64dc2bd7c7a50b320b9424484df16722cec5b386890fae22bc9ae8989169647049168b0a967315243d286c50a2e0f64bd78b3898a755345a08a1516da518caa0922d16ee2d84b668b10856f166c89287a50aa616c4aa78a07142a1ddc9ae8a09030e0adc505854905ca550c2448a0f0ab71b141ec855a92eb154c5c7897517064a4c3ad8889037e25f450c87d3234e57cc5b88689171925d62cd8b8f0b32154c5a296ff171a06fc9d682e51432130c2678b7b16e225d41be8b5502fe0b7c99a8c5327564e5a4bacb8f171a2dc42cd912916ca2dec1ec922d162a1b244ba83b30f2252eac15c1bf14013f1e7e3832314a548065958b7d02a20ddc355884d2402425c3fe8ea316d61db4990907f087a36da965c6cb0922032496552618d9658227e3cfc712f51f563d387d49f8f49847e38a52b0534adc5274fc79f8e5c82c13cb53165e4d745a15729a9960f7c25d97289f8f291c52b8a4314b228ec2cc87a507322efc9b480c101e6293c7e38a510eb64be4174854112ee292c4ab89072e1629527e3c5990b360b947e3912509121d5c52a82e914ca25da930ca5324c25c82aa6cb2d2a9a2d42b90ca491486291c9ae8a58a4c328ec0c38a571486) (ReplayFast.packedGroup 6 0x27c24eed007180627746db8ac913be5f6c6188263008657ec84b49dd98062b244f689dd14f64794269859b211236dc98f8439212e4b9c83f4a7b9b6e277456489ed18060ea453b8223265927766db92c518062b241d489ed13e62e5c2a8900704ee314c25d822313ba450c53d4c53930e5bbc62952c595920ea44f9900704524de25cbc9f313da401c1d48b9721124fac1118db6a2c746ac0f042238452088c13b8039281a41fa601d00719f6458c6db811713da277cbed8c3104c6425c30d93d30cee1afc90889eb14ee458460151639b6e33ec80383a9022e00bc1119163265a1544269908923ae425c34d92c50cca4c3429a83e10e7e277494686f6a65b27b41d4932f14ee130439589dd213659049965163a00e33ec08b83a9005e4fac111c243063e0a0c1148fc30122088c8b180b4a7d727cc9bcd3f913c14d4e1448fc2a65f425c140843d15254cb64f089ef0d9627da98fc43b087a4224205907e94ef261c53b9088a3af10ec8eb52f9a1365d3c71b52b9811a040c05a51d7823227b2549d16120fd2a2e71b89451ef92a0e043932f0cca4de253bc43b08724be251bc64b23dd257e23c92b8879f2dac5be83b516bd0ea61e783a92be6257a4f1ca97152a2a64ac58a9a92bf4cfc9d68ac913da27544f58a11076a41fc5778a828753257c8eb83a901c229dc06d90072b6a3f0cb17942713c50ea671b91d715260f3c4af900707525e5c5638a3715150ea66358a7705260a2414b828f20ea3f0c84d8f7d2ef218e429485390751475e4f88ac99592401a4b5c7cb12d5300e399954c957f50147be4a3998064fea4f1c5e32136080426fc2911ef90f3e4af8a9d09be4d0c9d683cf28c6278c53d80e1263e28e40709463137214a40b591d724361a3c2b5812926fa08ac8854a399372247c0d4818326fa04a21e7cab1155a2afc1da907f15de0f3c9f58a38a52b03841cf932c93c7137c9a193ad2c124d4a2e2d5871545137e80384df159227ca26fd00728da278c07984df0b8a4a54b5d90752e032a3c5518387150d5aee07984df057a426c383866721214a562b7856d073e4a524f1d0071c6e4cb4088839f13ee279c4ea89e5261e278ab55c0c9153157465478a6d07062a1aaa6d635212151b654f900728bb29b49fcc2cd13d14a5694a8826972f12a425089ea95070f3c9f54a7b8de6426c539ca7b0d8a1b1c5394a37946e4c3c541467f8cfe58ba55dd3f9172e12845cf4a63894228924afd46d14c62aecaf9895e957751b4aa696bd2d55298ea368a632a9a2aec2a996bb2ba15106a20945d018a032c507544193f22b740648ad09577510455d56aba8822b82b25d701169d2b2e08f8db693bb277407d8e37018e27bc06589e0818f03140638a7293bb297453089dd01f62b2aa36d7bf28d95826b0c876f14fe0564b128ea2a8830e94a2090749597032471b4abb95ce0e9456a944920e9104e0a78543082529ee5658a7b0d922aeaafac24f1b6d56d6142828905166082ac9c677229645b4120555794da2a3c1c58aa2aa9b0e241d09074925324a45c34c53a54a41fc01c843d18a6425a50ec77d2c625ed226fca1d09be4222a36d46f18c64d0c9d69353952e2a8454f8a9b152a1a241da92f9a12e54d483f513d8b2a5722892cadb0d122b92631ca5f12bf257c4f4468f8d7a1a3c84b4ac9823636da347cc6314d62ac43478ac898c7318c4bd868d1565318e3458c62a207452c89e4c538d7a090c9e9861b1f864fdc048909b016a30268b1815a925324a45b54a29815602cc5144bf98bba17ac35c47c38cfe1f0a5fbd7172a012e962cb859916dd13e63d284f891ab51b456d4457884e1b1424784568abb123cb25451991b60e1c5d244578b5a249448789890a3211a2054c9f9015a2b6a006c0a90aba00341f780a908ae052c75182b7048636dc46a950b1861235612190970ffa09a462940a9856e02a44278b2a81530adc1f7800d17ee05642d184eb24ee090c9f9876f109a153c9248049272e583c60480a90fba186446a40a9848643ec401962101512fde006845707de0adc881884f0296142473c884d16fa44943f687dd170a0b2c587912517122fe45fb82432bea02cc12d824916d63944737869d249253d4b3482351d2e342c0408b75195a1b1474f86ed25ee19547308f1b1d35449674e82632be9440e15b884f2e2123564ad9102856f235415b855d87de115c59593ad02b2157459448d5801a115c1f782b702963a8cb9d815918d631b41218b87171216643d288d5170a1a2cada90971302542c35e88911e42168487386b92ff219dc0bb8fc3049e066a46ad7110486198c8488c312492083c997963516bd0ade006845707de0adc5958457029600341f782b704862e1c5c488550f4a22945be971111aa49dca3792f916d602cc3478db10e6a542c89252f9a4ee5c4412190e7136213441339125848604b4995897581c22b3a46ac8d51ca239e412d8d3291ab090c924970926a62daa15bc2b711aa25d40ac8b29029a154c42991a7224925d646a82b7165e090c2a58853165a1a2c8d38b250d7a02cc6d848d5b0560ade15b81590296154c429912512ea469c46a8a19036a2b9a4bac97515f22352892c243293a449246ac1bf142e53a450842b78b362354ac9955710a6609caa681bf056e4be489497aeab2723542cd96ff15d606ccbab91292a9e)) (q (ReplayFast.packedGroup 6 0x2448ad83ad254a056c84d87270c5a4fdc3b590ec85af458483f843907ea2a9203bccfb200e36dc08b802f11ee10dc53383ed05ae42444f984d727a63f0cbed8091016a21ec43893f500ee17fc2fe817320fe42748ce8ea293e733ec80388f71b6e00bc08b8a6705ae42441f684370c3627cca1c909b1442492483f49f3822e00bc21b82230b72090c1388a6928323f0c43b8e370122456ca258abe85af0fb42448db7086e401c34282230c821ccc20493d320fe3f0cbed8091016a21ec43b887d11e6456c461935302b619a42e6909b077618b4a4b893912ca1c844f984bf0de20a0c16b4a6799f6401c6db8117005e10dc47b861b22c241fc53390912c6a17fc9fa887b14d250e484d8a218e0e2882534c24304e202d40488fc294cf36dc8038437044616e439993d309b63f0cbed8091016a21dc8ad815b213611e41038a8a93d7186c0e793c90d7d277e533848d14d123de8038cfb1e4223dc08089df07da27ac8448db718622b2445095fd281e2a4e848860b0f2a42724f5c3ed0202401c7908031086e36dc618930d20fe102484886012bfa4fd4450887b27f1277e47b810119f6401c79089df211236dc61889eb21220fe4afe8ac9114127ae11189eb154a12943318aac93d7088c24f84ab0cc62ac24efc8f7020233ec8038f21006210dc6db8c3113be4244afe88a110fa21cc05a800500e201ccb1a81730c32472475149df844616e421b8c311b6e33ec8038f210062183c39984db13be503c0f091a90c1641fc84e953525b247243b4801505e658da4efc89911421f2c43e92b91c6e11e484d944315dd23de67d90071e4210dc11185b91b6e30c408b89df13da27ac1f6930d20fe23dc8448ac9094a22844f995fd0cca424247bc3ed081223da4f5c22313da162421b86850b7227ac24f8545211216a427289370e661aac48288af212227d41fb953c91ef42445ca98068d23090c0f644379b6e425c803826311ee422421d8c0314ce1d0414082131b6e425c803826311ee422421d8a670502300c3a086150d22040467d802f017e21ec479843703ce19941e8907e91ef36dc84b88f719f62a4ca06907f087a2a5a549c69111ee33ec0938e371b6e425c80382631e420a0401b8a6707aa10f443d907f229e4f54afe909091ef122434881011b6e425c803802f11ee2a4c1f6932d20fe102484887130bf64d84b2f4a939b6e425c5cb8a9291ef36dc0178101212e401c1318f210502181cb2688a110fa4ae405a8e3701223f0ca0392570e02426a348d0071b6e425c3489089159610ec4f64691a3ae33ec8038db7212e088c2dc931f0502503483f88f70d22139298fd1d719f636dc84b900704c6088c2dc89df14ce041c21e931f1c6e41fc27284dd27aa4e8a8ebcdb7212e401c131802f022e475c4f689df211210f4997827d20fe0fb420490910e2617ec9b089f328323df425e87391c6e0184157974aacbf080c7be565b8e3a5e4ab20c2852c1318043138f0f1292252c3e5889b03ee000486e55b5850a3df2ac3c6710e7d4d7e67d907f2c6a4d7aa1cc72b14794d7e01985ff2e6a4d7ca1c4b958c0200c445088a310e624c4b9a94391c6e512c84d49dd93ba28b62538b94944f28b45134ac9805e21f44398ac90169506601792b92a4e5cd29fcc873016a2566002807291ef0fb498f86052e9a098c99688f725c6506408389592112024471b93f91f8529ee0468a7aa8db57f445088a310fa24c41ea94391c6e426c093944b8e564d62971c039023e10e497180be94f7042453d54198072597c1dc53f9882e5d3c848945b21354fd64a68871287201ccb9a909b00a638dc15d8f7ca7d70fb467d8117265a425c01c83b32112107421c80bf10f621dc479915b077217349a98fc326f319949e95353a802081c7be532d8072098c21e974d22aa02fa986cdb7200e045c01c8f2118620784a4288a1000a512a962c08d157a0154b99515983c23c8255fc15b21350ea66db8039200e088c2dc8f2118620784450887d07aa38dc1d493f521110ea608f83a9017d1a4637c90970c0a401c1318039044616e426e91591c6e041c1ea887f10ba1a4484d872d2122081455f515984264e8a5cbd089005e045c11185b904c6181421e80bf10f621dc43f88f311022174aff86912122426c39684db08c611e471b8051011a033c1478aef84163df2564c0052e25288608b94811f8619dc01783f70bfe50e49b0894b129e3df444d88732bfa588c7908e3704e2506a4eec9dd094a288253dc3f3087217fca0c4a778bf610f4b2d4a1b8486601a4eeca270956286a347c5bd042d0ea621d8439212e5acc83f4223953a277411184d92ce9088e4ee83a92686088a1d4d00707521a3c2cf87b70ffe25ec40086170d7629be33b9782844736dc53d900713ba04041d48a770986049c1118e37275a2bbc83f8a6f172e4d4a53bd08914ee300c55890970e3a1c348488ac9213529ee4ee934314f5314e35b96772fcd300e21d8717156129ee53d8db6972f0ea41148a6f051e0a5c7be840d21352b26307867115ee1ada53dc3a914f61a3c2cf87b70ffe20044bd861722b25f6a53dccfb005e401c4ee810107520c7c1218a7b1f86024405a887722b656d44764a7b99f600bc4ee810104864eb454b932f04e254d4790907f03c2228443e80b5000a52141da8a9a93bb36dc80389dd0236) (q (ReplayFast.packedGroup 6 0x4e048a58c2ea80b4c3455853f5ae622afa13cc1cf03a609e29eaca9f153a4de641a8aa2a61b074c33e979c957f2afc03b93f927aa4c349fa820c8f271e4c29d530d841a18b49bc8abf00ee5014986940d09864484558540d954220dc54e5405957e2a7a9bccabf00ee4de49fcd2f9153d4de69bc820d27aa4fd632e93eb042209e29f5c6eb1372074c159865ea7ab2afc03b93c995424e8e5518831153d4e0613c867d30054de655f934da8ba2a7a55fcabf2dc21364106807714e2181c558946f041e141c9a6535387ee2a5255fc20d0c0e2afc1078ab1056a4d4a55fc6070cc61d041068abf0982083c9bc86cf156245449a95379841a2afc33187410982154c558867d0dee4eb49975377845e498a9a9c9df13d14d36a13812895933c7c564493f927e2af2997c5e50c6a59fa996c5e52cfd3ee67dc82851ee54c7e50c8831142d4c3638a871f21054be638a871b21154bae2aa820f2c654b4e33e82b52e964bac37b816d25a616dc31a950525494bde5e783b52bcd485e90b9078a5d70ad48f95273979e579cb4d8b7516f620cc5bc52179c5650147b851598e8213749d189d1022245628ebcdab020e38aa8d8c9d12bce2f3c25192eaa35316dcb52517792f6274416489eaa2d3498c0d849d1ace2285a4e4c9d11391456608d8d2088631b644dc86d30d9e16d4bd191e7232613bc21851519372073ca03934d1f7b03ec94694269ef73dec70782851c193dee14497809e3f049408b8dac9d9f3b3c6ff8f192f223c7a37ec3f71ef50836939820d200201dc80186fd153d3dee1078cd69e1f0fdc7fd4a5da84644d24f0ca5d018e2782617d15f08bd02fe025845e817702ec00180be8f771ef43dd9193270207f41d04c2d805e01ca604cdb305223582106ca8b0e720832601d19d0f41083603b820d153d2f3eaf28b5e972f2dbc5b8883316d52e5674e8d33087a3a5a42ec85d1ef20a3c719405f81320ac402f4acb9ef63dc427a8e609593323c08f804e957f28cc4f481c515392ac613e8fbd12f52ab6b428c8e952718449554a8b8422181a538ca9d154220cc5514a6f93fa21da535c5250f4129a60908a67999a33e4663828505a622fc45d89fd1443456c89c49f3a8860a448bb49eba8b22c4a4efc12114e1229e306803f077256747874877852250ca42ec291052e3832336d435127e0782332c3ed07a1105e01884168c0f099c21bc28112f5105e0909256841b1c543859092816f48bca374077816e30c403b40a78b9a500203bc0a72112401c03b8435041a3c82053c0a7016f083c05b40bd8122302405e40a7814e01dc6188db708a241fc01c9007086a4564450887d18590ea60839404814f02dc1079097200e01dc21a8f2104ba029c844820d841a42446db811f006e45a4afe42d78c720abc100420d842a02da053d097200e3c8412e8077086a36dc1408037014e3df410690910e2657f48a888a10cd619b443e909b1f8602f404592f6814f00dc803825d0c0e02dc03b84352362226445088a322b621f442e96e7014d083610680b6814f0f5405392f91f8502de8038077086a33ec16b83a9086e090c3329089024a36dcbc18677082e42441fc80b71c6e501ca0d909b1efa0a4411240b7805e0234b119527016d1996121861b039e01dc21a845120fe36dcbc18033022e19dc332909b0e56501c71b8051011a02dc43d887711e62204aff9091040e18b47be828f019e118c9a082b30de1199633b80771b6e045c228907f0066114c21a8a2121221ccc68382071efa510c4538879016e022ca8087b7185d10de1d482d719f6401c03b8435086e42240928db7005e02fc43d88710cca42441fc971300a6597a332c07705ae0ea48038cfb086e36dc01784352112049405f887b13fa21dc8ad86651f864d4c2e882071efa014c47bc28503ed21fe15c93408ccb0ea416b84df84e225ea21bc077086a114483f8db70066045c05f887b10ee21f44fe88f322b6230caff9091040e3df40299443213610dc7e19353050a17440fb43a985ae33ec8038077086a425c6db802f04c6045c05f887b10ee21fc43e894d13fa23cc8ad885d1186137c7e183a921121c5ca018211212217eca1e44df84c619b49a990910e262f3a1d4c43504c60ea484d811718d631b421b90910e2657fca0182d520fe112422782031efa4ef41468e372e4641d221bc1170e5a18b44af8e37040e5d1c7be43a9a886516c1d4441784220b5a1d4cf7d040e424216bccfb200e01dc21a8f21006236dc6188117017e21ec8a795fd15265052111c34520e901de03b820f200e01dc21b8f21044642246db8c31006e0b5c83f93d52d6642441f6871d2bfa4ddc45088a3213621f449883d51e1e485a16bcf21006e2b2c21c80bf10f6453c8ac42239e42401c03b8437044616e46db8c31006e0b5c1f6841721221804a3642d780ee10dc6db8c31200e5acc83f91590752226c37c872b117a426c08d82d50412137a03bccfb086e088c80388f71b6e01dc84482d70cca424420e871d075a4a942a688b308420f844f989eb14de277a4f9c2d707da045c1218ac911860b6a332ccfb11ee36dc03b908905ae10dc803866526f25e0a332c0772112401c21b89f30b9e426c3868cfb11ee36dc16b866514d527ce67d88f71b6e01dc84482d7200e045c01784370c36073c121827114d24fac7e1887720fe) (ReplayFast.packedGroup 6 0x59bcb8592ad0c36073ca2e89d70d6a1a7c95083ad254a4654601850893af59bc956820d2e1612f4a2e861b039e463cbca92490032275c34e8a6b21de46543cb863f2c660f94a5b545d959258c4a2b49d7a55a520c950918728d912f610686f90d521aac4bd89d7020251746bb8a6d161202cc25e545dace20b0a4ebc20d2cde5c2c355897b1aee1cfc0e78a790d52186c4d8971328ba21844eb80f32c4a13746998e9b1cc232b473c83ed02360892b89c97b1aee0b0ca0689feae170844b3755cd9ff610e47fe546d8c36073cb8595cd294a1a74272946cae17073ca2b89cd159243bc27256c5a0061c0c7ff4f798e161c6c8464a67897a0b6c53388bf13fa5b147bc8fbf211a0a1489a56ef9a6636ac27a8db4ad8b5204bc24ac99592335c6c481191ff927ce4f98cd69aef4e1c6bb82492d8912f66c484bd1ac15b9e0908c8ead8b3d341488fbead5b2d7c2458b74ace30384a37564d8112137402e8486ac6351b4ae6c7090e3e400aa36cffd0e164212535c69d0d5e43bc8ca8a6b0c7d515eaee8a2ea82f5c4450195dd106a070c551518f8ece463aa0ac63f072d500e7bd82c325a54e1e7ab8f9b053a400a922c6b1248949661cb9258a5a72c44af592ad1629227641b8a169057015444e420d841a080c3034385855a0aac1148b4120ea2d441c2838710562b8a959c00302b545ee45f914f282d28e61558a38a2d710d4b5651518c720abc0fa4a8b806600bc6d549f39ff60fdc7ff494dace2505213ed3cf157d088e3cb87fc841b08347be9097129a42442fd90070e2636dc131897b050209f410783a91c6e31b46358cfb022e00bc4f982db26c2426c45f83ed2c6a0fe4a1389fd22be458484491350b4211241468222929b083480390971b6e098c4bd8211050108361068f771eae1c543038d6104c62a2c7ba94570bf622fc45e894d1266192432183ed280610d421e91611ee144ee89d944299eb25148bd4ca59de60ef47fd420d8c0e083410892b284f3160c1a2809d0de9083613c820d155b2e144efc1c114a909e610686f91562181c13c953b0cc65b8439c84d122c2083c080964d13be2ab4a03824305b622fc4a68871194a014c01780712a7a4e1c67a90790c4e45aa67ac43d03822daa652ccf519e2189c2ff8642955b277c556921705b600e445f88bd10e221e4652953d07ee422cae68e2e994b33d41d48ca4955b2ab413180b3211638c483d828f1e35277e6d78db1191e58c46d544bd981244ec64794431b6509e6303820f15622a2c39c867d0e82181c1068279096e4f0cb2f89df280e0ad4a1391512d3e5b1213cca8b15621ce433e87410c0e0834b738279097a15549e189df056a454496953c3942645660e089d884f32ac439c867d0e8209e49e184dd138251b48ac56e7841a1be48008cd71ffe36242fd80530c4e00bc321894f10e60454ba19710acbf597c66b567facfe32f2b62c1bf2b715b0e1478e2cad5b0fdcb5695fead770234081962301720fb421a84e4ad6b1ec49b156a587da1392154c2a92d6920ae4158b8cad0b18b423c9120a387470cb88567f83c233c2b38d6711b5a040c71656718232043c69050f180b243c297ccf1b20fd3dee7bd96c2a5674be49599000acbf04546c4564da002335c7ff8ffb2c6317ec1fb803326c157a600081f6abcb3fa41898ff8832739e40c98d88ab3b0704adc553d80a630b2a06d40d1a42042c64755058a9e15548af49438ada250a948c56d252153aeb128a42962b2c5441a8b0e923324642be9644a8db1b54bce545d94da2c3c0e189fea84716ec5c249cba846272aa2dc39f10c12c6eadc81bf13a122ce2aa967b11662c6aa2cc5bb2e21512eaf48b3e980758c460192a0a61b1df4986543d80a65ad2a19d23720ed508e4e28837139d2e4e2578b92a82710a4a09541b8b6e2182a0cc52d2c7550566798c8f0212329214fd41520f20fe4678429b853e0a6aa0ac3f307ea33d2707cd211c1a38bc9ba8dfe853f0a7c70682991c1d0a7e152829f1e990a6e7148f6f05363ed2a06c105022a32926bbcdb31ac20a746bb539b9b66352464793818c4a4ae29bac6270c02190c9ba940e8cff4f7433f92aaa61b2094b039614a5731804a439806a0e313aca754b95a0e22e547bc82991f7d41c67da9071053a3dba5cac2a705423d3255fc4872e1a13724a9c3e509b909fe13f9800841b083455f900100ee2a2c7ff870f153d1bf615990408d9f29544188a56899b0a0c157939b1ead083655f86cf041a1d0426984cd0c0e45847fd8fff2002362421e86fd1549083636796c504191b3e03b8abf20022a2c7ff870f153e01dc13c820d0d9e1b5c36e86db0da226e4bce8a708d9f2e5455f900112a6083436786631ffe17ec37c946f0a0e080c1078f5719ae189c321894b10f23624558802f0476509c12192b91c252e564a9820d2fa24e024d5c7952915254e03b820d135629c430386630ffa1dbc558930d12a65eac9528b94a80b3ffc1f686491292080c10787cb1eae44d466b53f98dbe52929facb6d16de20dc5b54a77811a040c53b539b80aa5ad2959c70f1ffd30be0828e12957f2afc1918c2f00ee4fd49fc4c2f957e1ff4106876f27ea26ac617953b2566543c5cac159152e29fcb128b94985f501455889538daa09e43fe876d0ece30ac3b7874112a64e6c30392a525d5254e26e85a512a6)))) (q (q (ReplayFast.packedGroup 6 0x4bdc715482b841a1374415804329e920ae4158021041a1374338861b0d7e503498389d090571374107882b041a1374010872b13ae004ca06812b159e21767bd89fe90571374415820f041a13740e780210c361cac1d886d705661c9c338812b232a0e5c92c87a10ade4c44430482b89ba0834010872b07621b5c0e7861b245630ac15f89d72e7a010c095885d10b1137610680210e560ec439386f909ba20ac1218e0f025a083439589d1185e352a415c20d00421cac096820d00421cac1d884dd139a27ac7bd882b086a1c9c4bd93c50ce208f410b86f922ee0b4c7ab8ef307da155488388a70dee3fec1df932e939b083401087270e560ec426e82170df20a0c36b966f03a60acc4e682430d5a08acbf894e31c1e2e5c33f92e714065f9403f802b14d743cca374a03abce2f3c97b94a71ff636ac7b8907923ae4b124e6c0212cde0acc106872b025a0834430937117ed20ae4bd820d00421cac1d884dd0e4e1be43388b970d7e186430b882b12eb30249e2482b9ca2573233fc54f0ed21e821d8c3af07625ffa26ec20d0d5625ec35486a300421c9c39586f90ce21374b3781d3047a2f247bc93c5002602143f993cf278e30fc7289195246a57347fe8ffb07e62d6226ec20d0d561a8c0108727042e19c436b966f03a630ac9159195072e5cf43d0976b0a5208d426e82ed26f919b66a58d20880f101c00995fa80432a4c01045f98cfe0ac4a1f4407959e4bc4a8042a99c2604247fe41edabca3d5a042c677172a53da010cc3b14ce021410680210cee074c82489cd080e0aa430d827103da004c58d42a9940602141068c3b14ce412410b808701020aa435886b507a24fcc2fc8127170a16eca1995ec8bf341249f98a6716da090c080866d242e2eac91b95ec855300841068a0312ea0214824918f12f6008461d820d03a619dc53389cd1406085c040807b17923de49e282a90d763c7c8ca85a514d618fc1f287e12cd22c0c8cb82830b06112c2fc882b1bfe096c709482b9056096c78e8e5b1e2d20ae7ab882b1de517e66d98d211cb636b2154d3c514ce17e430b93c7187e39447ab90031c2601541544e5184b63b3a501c0851876299c5014953820e254a6a5cd89022636b2604cc3f278d21761cc8860880f14e4203447fabba284a042cc3b041a008433b81d3010a186c138873f10ba11fc26886bf13ae4654009840716372b3ca808947a99e51ba42ec08510ba083c25bca71096e4f0a42ec021041a0214138861b187619dc0e989d7002600645679501232a101c26ed4cf10c112deb2f8b1b2dcd021661d820d0042021435286ad12f61cfc26884c9096e112c2298bc91ef2085c4dc867703a646541698acf2a020d141639421030e4744a6785370c7d0b4e00d9304810b1be461d802103a60834042873f042e352c12184dd020211fc26b81272d6619b442e921705a6466c45f88bd1c1e27ac8a78879011a08ac11482c703c2251c9be83a51ca204e4932466d9eae3bcc8018e130cda3fea26ecd4b048630ec39f80850df213744a9811b13a1254e7ab8ef326ea3ffa26ecd891812254c4f583ed10c21374079919a985f046c6174d4b9876085c39f80850df20834010867712f61afc30b8d4b024e4f149e38c3f172e02cc5384d4b841a0084042897b18761be49e286770d7e185c4bd92fb01322b3c158921f1b66352c40589d12b7207145c452fba78e30fc90fd20114e130fe6c48d612f2234824a9cd891ac235246d78c092c11021661d820d004219dc0e986a30d561cfc10b808508fe049c8ca840712a652fca374953a9ca08fc48f83a4880f14a429b94150f41021610686ab042e1cfc351867703a630fc3db840701322b3c158886125f64da407680f3010a1372203d1eb232a101c1cb87a1246a1ffc292921f09b9101e31f840712a530fe0e994e5047e453461f8013004a59348ca8407282a48d261dc021041a30ec33182710c1e195478f4c3b842a30ea998cef32b9a384c7fd803703c24cc49ec52d3823e041c716519b9b1236cc6b0947d1a4125d6a37809912e93de66058c4104b62f5a61dc20d0c1e008433b81d30caa30ec6bbc5f1294930ee010820d0c1e198c33386551aee412478f86b509ca136c33b81d30bee48acb9e876b18760564026812903a6039495782ed22593c7e824867703a6463ca524d77ac6229a40989456972b1edc5814a6994d22e547fe8f1f19e52e5608c811f19ad2c6e08d965e94d3362478f8c8e94cf3de4b624021acde083c01044bd838a5c42010c4bd004203ae549904880435e9c5ca8243097a198c37c8021163604045388a670325008625e8d770cc62e541218021020251b4b3889ea80432e5412186f9097a00844f58a69270d008625e8d77041a2e54b3781cf13925fc433181e70d5a1cfc30d82830582466c26e802108ee03cc075802b27d218fc1d2813d2231466e5ca966f097a090c33186f9280a29a653489d09aef3dec16189ea972b12f44bd97a71aee27ac161967116372c6c53844bdacde083c25e49d78d565e5225ec20d2cde5c2c956861b039e12f4a0189d70202517412186b50d3e079c5ca919b0a124a94098946d25a6037407080e5074a26e426d87b7232e576caca855505da195aa36d3871ef2299a8cdc1590ede153c014919a972b0b045ca92d2a8bb500c4bd8d772ce24b4a4ebc4bd041a) (q (ReplayFast.packedGroup 6 0x133600c80f5041a0084338860f0c5a59dc25c86f127d65474b3743ad8d6a1394358877d18064a844968509075a238c3b3801721d911eebd8957084ef1bac4dc81d30df90506a2d82be81eb0064010814104ee26cc502966f01ea18b4372863513ae3ef456540f5940a59bc0108019028209dc2669427013249bc23d80f5042d11ee10684ed0042501c35894270ce21bc423d81d300321df49028341172235dc3f98aba899b0834010867102821bc4502966f03a600642da87b1152626cc1d8877d240a0e5cbd884810a4a4fb42668a3c940b26cc13b8141003208340108671039e186c50289b90de2479c31689d715963ef45018b1095970aa450a4a05841a186c4d98021140a1ad42148b1a940b08349e9802100321b944d982770282281423e82111596083cb3d4acb9366275c10680210ce205040e7861b27a628f40f3952b1aee4fcc1cb8b1102b22db45c288e515962e6a502c2a910b926ce13b814100321ec42da820d004219c44d9966f1526138427286e508e6074c9028667125a1fcc5028b90936709dc0a0820d004219c40e7861b161a28f422889b30de2138c31692ea936700643d88021041a28f42d287ff0b6a19c43728479140a2c0c7bd89b3231e5bb2586c1cf04ee050400c820d004219c435a827109c24d6427286e51ef626cc33383971259280ea1188e492eb2e645ce8ba309162ea2472cfb91ff909de080814100321ec42da820d004219c4902827711ca59bc4ba86f10c5a085c4eb807b010e2a4c501942701320e7407f4a93acde169435a897b1ef22c0a501c62329065acc1218c2f1406383c8a28f751ac24f2c7b9497591ca59bc0e98277003248143d8820d004219c4372897501b2501ca5986b12e7a35dcb7649758efa0ec409583972f62120429293ed042a48a2472c27712dd195e107812a84ef006490281410f6216d410680210ce209dcb3786570de218b410b808709b6169435a844b04f23de44bd465784ee59bc0a0801900421b9432b8f0d2a4a51ba32bc20d2cde0064902877d0f62008426680250dea0e74a3744cd8d62074c338839729162aec011822f05dd09de00c92050efa04040a087b10b6a0834010867111ca1bc42f286230c5a18dc32b84350b4a1ad422887ff12f64c94bca801100260054021879722e22b3c13b80ff034e14ec620803d04922f5a13bcf7b12ea133413b824917ed195e30d81cf09b6021c32b48e5841a186c0e780190efa008433886e509722ba423c93d3147a45847bd81e727e626cc1cb8abb160e2c045848b0d14da0ed40a888e51d2d050601080190dd626e437387b10b6a083433892690efa274c90282bd056659bc0e7861b195e49641cb84ef2e7a16941778141152604b44304a9389b610145494c3b8a4a14d49f64c2fa6623622604c71f2d863dca565ca2b15960a147db8e6f09ea3f025c8c5b5104209e2535c71b1eea0a147dd492d8efa5f1a05bc671039e186c9a04019803229ac05b89d7172902de00c8b91041a00843388c09010e020410781272cde02dc37986ef18ba12e4a41946f0bbf074c889892d26ee0e8a05bd66f03a60acc2ef84b9137202da2efd66f0566074c33884db0dd230bc51e85df016d30be82486b1294a17c405b4c0994d62e4400c8021041a085c60486f32c8612e49e98f7b159130265c896711811195e4dc8671147a2a4c26d87970ede4a9432b4c0982522e425fbcf4d1f6e3c6c6664bab82820bba535c019041a008477e8b910ce218b437680e50c1e2eac109966f03a60acc78f94a5045617c4535937c975700641068021172219c431691f70dd92e565c289df27a92e4600c9416897b12f48e14b1ba4924dec51e44cd9ffe38bc04684cd1c5d2c568408cf307ee41da13bc2771e1e335a4ebc9d70e3e1c647ff4ac9962a2c4255dd22b0eaa43b2549c9b909b64654be349d79ffa1c6c84049c997222aea4bacd611b5e323c78d8daa92df083c09848a79e32078483c466d9ac20a346d442a98cda4b4c15444dd8c0200c492b44cd9eea41e48228e9b039201549de83ab007204d4a8d4447a78a4cac4ba93c71ca217f42668e1284ef3d5c6c48fff044a335a00cc20d004200644b7820f09ba083401088a7003225bc02b86ab0d5a2e5c04d89c90d4e090c39587270df219c413b844701325fc44eb8081010e4df48c096b309e2280c97b854f0cfe46a4bc485f6940736ac7b88f1526ea41e24ebc057172e2724106974b27e217dc33f92e7226246c24b7c6ab0e561c9c501821680331374010940715260062415c0af26a1006601088a7041a1cac3938671105622cc00c8bcf2492607c098917680330084453820d0e5619c439388b312f61374415861b039e1aa453c89d72a1e2b2400880130032011c09880f9142225bc3b396ef240227a2453c8a7041e137401082b52cdd229e10688a70d561ab45cb86a700421b744dc872b0e4e1b0c10b81e7274230acbf8867f11c6579c20e8bcf294e56e4939814f164d229e01084dd056a229c549c20f2cdd229e01086dd13721b5c26e82b5057a08343958671114e073c30d8c2b10b2280e564813113a121660e7922b24b25cf49c98858939b33c483c83f920ed229e106802110571c9c10b44dd841a008439587270ce20ec426e81cf0c3620ac35582710d5a3dec5cb919513d630ac33f92a5114e083c20e48a79406) (ReplayFast.packedGroup 6 0x834338860f0032401c67d8e37021a014414784b70762106c0e984310bee463cac244b78032401c147862d041a19c43078cfb021a014420d81d3086256142e785a508a249644dc8d0b133d10c600c820d048609c40fb82d11b6e3c842e595ad117d106e00c8021200d101e10686770032101a07ad6f901ea090c26e8f20880f4f4c35d8a1b1e410eb604694ed23090a7e00c90071f860254067888111765e0c16841f7a30607da14ac125052203aa13ec019200e090ca039782832710d422892f881d71c3489d40d987da1024b9a803320fd00861478fc32f0633d200cc019041203ac00c8021041a080c13e80d9003200842de966f0bf212da06cc20d0032008406c80eb0cc6080c2de873f04fa0184100863b0c7a178c2ec86f90202134426b84c50d7e59bc12185f90a3a02644f58b9701fe0a7ca9a91c920e2069c53895bb03264e6c16d88bf229e57f478e82951e250a7e5e78101099a0ed420388bf05b627ca13ec6ab2df259ba0e8c29f162903d613896f881d7006401085bd01d6006401085bd255a03d20a0c671239d036600c8021055a080cb37402180320824010405f8bb217c2010c05f281a050401081d12f4e03620e8d40d02821ee202fc019075a0504a06802101b209f43be820d0e560ec439380190c72074435386ad29c63c1433f805f2cde215cac693fb0f2e0044033841b086109f6106872b07621c9c00c86390ce205043c9802111662f3c13e917719ae60947ff427d979e00640e8820d0d5a5fc4a718b970cfe4bdca9a89cc82830504331820d0d56006413e873f075b080c230966e84fb0504331820d0d5625ec00c81d10d521a8c3c980210e56149431e82032cde3de45e48acf28ca0214009827c82831e4c010801903a2083436c83ad0762253423f92ad0ce218e437881410da619b21d6c6d9004200640e8820d281a11fc95686710c720eb48c784612cde186ca524793803208243c947b9804227423c9c20d0032074401086d903fa1e4c3dc8525281a2164a1f89d090b35034106801903a2008436c81fd0f261ee429291eb055659bc30d97cd13a1149639f91eb0d461aa434b98110da648a429285552a6a2afa3dcc793003207f401081d1041a1cac36d82af05720ec44a689d10ce21a8c355922710b259ba3c9c02110ba1ee4956879290bb0084a0680d88f73006415c8021240a1e4ea06847e8dfb289c51746d984160062369c3972f6119b661d84808be3178c35f44ed830e51ba266d07d1e2a41e49c08cf088f75ab424f848d16b5111e65e8cad05fe33a2203d14f11e659fc45398071e2a07c6019967883db18e40e886eb10fd03d61058a671729017e1018018804300641048128803307b400c802100be1b6436d81f1080e59bcbf1820d0042017c203966f03da006436d867101ea08eca92886081eb0084106805f0e4e101cb37872b03a6006497786d30db21b6c33882430d561a9c35694e301ea479c9a7867f09d9101e10781f180be08340108727042e0834010805f0e56006436d81cf0ce24bbc30d91e703da1b640f88fbd14d227fca2c88e483e30064010805f041a1cac53481ed0db607c44ff84071ef507c6138885c83db0064010805f0db21b6c106872703da07c410b966f00f6509c04c926f01fd07c6107805f041a0084395813083db017c10680210e5604b20a0c3b10de248a41cb847a81eb30845f78c4117ae318438d83a881b3285444e8a1280bf050400c877d0042017cb3797cf284d017e0f8805f13ae03d41068021003205040f695eb22de280a02fc20d004200640a081ed01ea1df44e585b50ce2183c316973f0cce1bc48c093f90be21ee432f80d9042259bc02f80990f26522a06cc019041a183c07a89cb004218b4338814103da1bc49fc85f10cbe1ee43be80d9088e26acb374447842647da0f6c6eb03d907c60a0801901ea1df410680210ce211e40f695eb0de218b4a58843508a207c42718fbd25d659ba0f8d44b0202049c10b916f03e229ac154cb8513be2a7a0f8cf571b123fec7ff8cd703e217fc01983f7077221d461641ed8dce0af415a80b7816e59ba0a0c01901ea1df410680210ce205040f6897b2b0a1ae457689d70bb2186c9f6966f088e1494a3292fe83db0504154801901ea1df44e5820d004219c412181ed142a275cb28862d2cee1334af586f11ef630242148271185e11544d944cd841a00840a082a903da28544eb80190c1e4facb8541ed825a050607a8019041a008433881ed099a050435c8aed0c364624496966f09c60b4c3758ace828307b4266820d003203d450e84510896114c21a877d004219c412186b3028257ac7bd86fd04e226cc50284e30de21554a0c932f172213cc652866d0e3628544a98e0e940b272c37293f8936713bc3dc8b91104d05060f68019004209dc0a044cd841a006407a8a1d0896114c4e585b50042183c316973f0cce138c37593f92bd617c43dc8f7b04f2197a0f6c0f5003208340108671099a26cc4bd86bd0d722bb425c85d90c361bc4b3793c513a6111c159944b2ed61c6c0f649b381ea272c00c820d004226cc35984530972112c4dc8a052bd63deca37975d2fae2e442979778940b006495e946e936704a404380f50032083401086710d6e5edc26d861b0a42153c375847309da59ba37ecfff1eea0a3c71744ed8b6a18442d382792eb9))) (q (ReplayFast.packedGroup 6 0x2b45b8841b0b9e296407a9463268657cc5bd8b6524962e32056c5cb052a2e9410385b906b20fbc05b80ad0d061b3c23893ad0d7511c6407875b086102b605b82952be602b2230cadb03662932056c5cb040e118405693ad0f7102b64838ba509ce11c43d280ad13f22804505817902a2319c48b96b90bf102b6b5c80ad09e6145c3ad81b52cea2b7456c88d509125b2a28bc1b515a511c6abc8ae4816f0a541ac85b907de172c10384710a2e518c9a19675275a122405b86ce8a2f0a541ac85b907de11c428b86d28d072cbc4188b2c8a2f06fc3674471abe60a541bf837d0b96081c34184710a2e4eb43b145178b5a139c33696b909ba15041da8c67123a192c484851713b2281c507877702c65a5228bc1bf122a293a26eca0b037e292a238ca0d037e2932230c4dd141902de42b80b716e62d745c0851716fd02de42b814d016e1e9442c88310d1209c42308977166e11c45ad48598a86139c2d68b41246e2d845bb877702c64cf490e485796da2d645b78b6710622ce2138c83104e1203e2a181b3029a2b94571883118b51ee650881b515bd1aee5c0883116fd0a561918aa30d76172c1ac8a97154257cc54f93a3052a09c44bb895723da2a1a3c9c42707b2122c4918903087d1aee19186ba83db15040f64781828e1424b1246bb8d7628ca369d31f14291aee36989e92792081c35d8a7f1542081c949892110d64cfc5438a9500de257236ccca9193d1b4e551820706b22a8453f94e90d774eb454d4683830e154c2e582072612479426986610ada166c32d87410e7e4aec139869b265e1bdc1cc966706ae5fc40f587a08cdb13cc0a694ea8bf34adc50745f18fb248cc94945d187b225ca05bc0b71715173e9d68b828b9b2d944188b628b97167410392408b8b1b3c52c455d90622a8a2adc5c5153d02262a5911500b2022202ed47b0589016602c805d224d1496267845a852b2be414a44dd836a2b6a230c59518ce454c444855f12fa1f5a05bcb8f17022d8c5bc97f316dd01de03b80b682230444b2e965682230484088811b19050e365978b8f08c2295a1c5c38d07162b42266c14f1d8112de59e96f686330264156831888cf119c08d81211921119e6c5811519b111865a9930f16850a7e14f946b16890a7ea33829e840f21242308aa3146629fc4298a9f105e0d64427855315421e944528a9b05ca081c8d384c3152e4b7c54c4207905e28cc53f884f15421e944528a9b0b36154c54f89e9150e058c2338a992a86532c54b8a9504e2152403789810f2207cc103446785ca12243d292df0ab64d1c54b4461905e16e41ac884907dd10c6ab98a568837203c52c40f581ea2862203d40726e10eb69b4977a870b133c098429fa8922b5214aca5f152e2a8ca318689227a1e9454c85c50aba25da13ed76507363eb4ae98781285e1a0ca1785f703d254e2138c689227908360708128840f55dc8d741ed8b1e22a2091c12319ba047464541938226047c641414982323472075c0eb142d03d60df8a5881d7295c0df8aa081b32b7457386cb15a1033e29b94ce80ef01dc128824f1bc102de7ef8d8104d23baa03bcf3f04ae3552018c4a51419008600c900719f604840108019200e33ec1068031211202dc848871d00ee03d403b80190062422480380b721221c7467d82031e424c6426e4077841a02dc01880192112401c67d80211efa085c14a909b04fa25ec03b82711f8502de105820d003200c48448021200e33ec7be8053052a426c13e897b00ee3f0c15a942708623bf41469075073a04c4430407780a6006414282d103ee22ec2e8915b280236da018c0210032401c03b820d00620aec84d80b721221c1c55640b7804200c405b82ad178102de01882072cdd00c60108019200e33ec1068f7d00a600c484882170c4e02dc04c93d304e22b3c21a845105064be205bcfc3050a5e0c0fb4031803233ec7be8053039208348c48021200e01dc018909b0c520a44a2181f71156090c43980b70cee026468386bb047e114422987b71b6e30c483f8a8b0ffe02941d5886300e24c940a48ea2816f084498c40318ce218b423c86f112be0af405b40218032401c67d8e37021a0084848803121121c740958a14806300640109091200e33ec71b810d00a201dc106803121361c1c14b935f170a0b6430c8451117e22ec8a78881080e3f0c04a81b7019900c60188019004242448038cfb1c6e04340288c6b041a033c1579151081a118423184731b6e090c138802f075a3c8414995fd20ea22845c8887d10e64fec22996bb2c46004425f92d92c69033e31c820d0ce20064803810d00a23f0c25b82890c360a7c23186ed03da1bc2018c019004242448038cfb1c6e0434028820d1efa462414797932cb6189c383908903ee426c12181931479008600c8e37200e33ec106860f0836426c14b8021040e12dc33b803121121c342338b1116ee0e14ad286ba806300647908031200e04340288db7186202348c283ad117e22f4231887110f20364a2980b8804300648038e3721360a5c106860f19f60434028807718da31ac7be943501d618a445587cb211207dc43988831176090c16c80210cee341c35d85a5089602146db82c7011a51541a280cf038259a436287b11711008600c80208837006420d8aee896f3c84803810d1f864c64144941f05a217348bd441b8c5a) (q (ReplayFast.packedGroup 6 0x2c42e7415f8596536209bc4eb2c0102c60e0815f038620bc937815f038620bc52389a5134229a42c685b9140628d4524817f06ba0b7c1e5962514a20dfc29f8a4f12aa145cab7975d078e295451f8a4d2afa0e045258c67122e247449088d91212224c19490f70442066c10f855f0f5a02c48a983b70e1e4b5c28d83db07ba04dc92743cb82be070c2dc875f14050dfe5238a4905be0d742dc8a35140620bc308858d2c4a294429f92ab0d860f1c525969b06fe29321e3d4450aaa1df41c6c6670f410dfe5238a4905be20bca2297c2838707040af877d14d2268c4d38a4706fe038cb398a3f03861d7c1c68a5714aa0f1c2f68a48878f16343d3838323ba237c574893b2b9d0dfe0af877d1346269c0e1838d14aa0dfc89986c3073a061c52786110b6e16344e991db26e248bc06083cb149a5c1c5258083078e199c9b743cb8d86293c52a849909d616841e5910f0b061bc4212896d08da292c486893523a90e362a7877086ff057c0e1875f14ae29245348a4705be05fc1be836b0a9e293c3be858d06fe29342d0838d09d20b7c1c0881d13065a9c82544e98ebe0df4524854f148e269c4d1936905de4e6481f968310310e3616f817f06d618444168381073e260c51f87570d924e5c82341c394d2057c2c6962514a214fc1c692070a0e295c52a875b23fa070a1c6c15914a25894523861114920d7416f87d514ae21049348ea31d2628fc1bc82f105de57e49d585dd0bd6008c00a8e6b2f8609044718e75050a4b721bfc37f0a1e31520afc1c109d2269c4d1838d14d6057c8dd8a510a7e290c3c08a59105e16342dd89d32c1628fc52786cb0cb22934213969b1496135c33093030aaa1d5c3b684fb122e243423483d725e9196626886a92dc1057e1c68a4314d61e045238a59134e268c41784e90b72292451a815f2442201435586590a4e1dfc3bd88dd0d8654ec39c8a4d1112254452587852dea319c5284a6b838213a4b05838d14b2290c523935d149213a45278a6b26ba29243bb86cb072253e44098a4d1312192c35487b7134e268c42691bb0f02482459a8a50871b16e4ace81c107192a2e070839905890e36274838d2c16293a1c6ca6914ae29643d2970f14a2291c4d389a3071a0c7c27485b70a9e2a2c52584d70cc22a4c52694f90a2628fc87c86c301c2533c162873b0a6e08a411b95290d7d2a4eaa290e1077e01f4041876912da5842545ca59148e1ddc2c696a114d7274c51f438d871a29a40e08a59148e5bf45244a698382290a533c83316f528d64bd8379143b0d9c4384a0386fa21c4bcf836b13e70d745a9415f8b7256e4521878114b2269c4d1882f09d21634524817f0f560d7443883790d5654ec525815f14a2139c32c8a4d18ce245cb0598288cb31aac268894323c1057e355953b0ede14249f9815f0cb24722274c1c109d118c62d291c70a5647ea274ca4314b227cc2748a4726ba274c52444e994aa27cc52c8a430b1a28fc3638631148e4d748e08a49131226344c78187115e244c49d81c323aa14f45258a1d14ae168caf0876f149a4e6450184e8943b0dac17482710eae4f8a50dc77707225a2a48cc6ab1231281641a8b70940703040719357149d070e8ea81c293f715bc8d04407873a101a4f9ca55106a2962318c58d14aa28fc5238a5914a256f43bb86c7072214fc31849d7906a2d524e8c36d13a1274e2dc922d0b9d18c64c78631127612ac0e149d186c22d4a203c18f080e450a14ac5990529273624796e2896f1be425b49cb848a59024e4c107258902f612480bc9367150490c48a98aea22a2453c52d114d0ec61d8938a8837122c20d4975939225d24d5c101172512f608084bc933f0ad4b424981906260724b6c5552bad25761318c348cff1dec33f4851815a21424a9c7b32e792536056961891cb2134bb643c98cfa522a0afc15f0791110622098088f831f0487a48a989e24b52453c5212c75229605692ec913b16dc907489588825fea43fc83125bd03b607989b901d921d63e092e084cf4caca808266803300648034871905e006211dc5a5229a53dc11d486790861fd43518697292908ee11d8239013a117c2ed80132d0e0f4a42ec53f0a8e28d242cc83515cd215e24f8a0a83874e9c0e1480fa37e5964bb947b989ae5bea0e1ca4d0386292a3b1ce81203213d481a46cfab2226b2341c0e31531070e0e185a913b212648e98a4e8bf3153c3d0451582fe1e9c2cc85148b9f12f48ac89e88b971344b7244ad836e2b92238c4ad094e2d62230c0ad28dd0dfe2ca9334840f28ec5718adf15ba492c56c40ad864602b205bc1bf148502b61bf80ad08e2172c103837d0b9e49bc4e9975d0702154cbdb93ad08c202dc0bc81b314aa291c51f8167112a59d42e8c4c3149d02de0ac8a3b15c62b4c56f814b224a3b0c9a19675098602da2e7c0ad06fe0df4b44942c8a2f0e7c37580f313f511c61bf84710a2e28ec0da91568a2f57cc5754471a55225ec0568611040e5a2428b837c86ff0c8c23880ad0b96081c1ac837f06fa57cc2a9975d2f6e0ccc5508a7f152e28cc9d68a9b2c4a1d6c2a19749276d163e1eb8866818b03141668e1c88e30c8c23845178b3e1aac3fd961f039e074c13d4471840e02b41be926f18c5106e1da858f0ba10a563d3817f124d02b619180ac816f2b8c56e896d15b102b614a85cb040e) (ReplayFast.packedGroup 6 0x58c2b25095953e41e60d98a548053285452a8b850aa602b454f8b2d001a052c4d7835d06d625ec5a88b8b0b3e213c57b963f2f8200a4a44848909862d845b68b7f0d0a5da45bb5075b032461a825d7c51741411e4388fc29c5338dc40e8e28a0831ac44d05033905e49bc8244fdf8b0645f42194fc1a04e39f41858ef89f3b594c0154e9d851a030a737ce6f1b0e091c6ba4e6f84be094c7cc4a2b993e37346b88f1b1bbd280ea80972e84ab09547ce47639d3a1d8c12f82611b8e378c27a8d3a93df2f544f78a2b2dde092473784f51f6d1d8e3b1826b29a527be4f78a0329a528863e58a209d3b28acb7782631d3a41ec27a90948dfb21c484b425d8dfa0972317c67d0bed0ebe1d7862e84630ebc11843c1875e0f024d0c3af134103be1d780ee8f0b0ebc3c2453f875e14fa433c3af10cd09f61d7827c875b0ebc1d64abb875e2aea7dec3af2451177e1d785de8f770ebc3dd4fbb875e46a27dcc3af22d13ec61d797cc9f3f0ebc95e4f73875e46ea64ac3af19293d361d797f09e930ebca174f41875e442a566c3af15993cfe1d792449e3f0ebcbce4f1d875e5632472c3af11c93c3e1d79194994f0ebc65343c9875e0f22782c3af1e093bb61d790409d9f0ebca714ec1875e489a736c3af26f9197e1d7865e9cb70ebc9574e51875e498a707c3af2cd537fe1d7959a9bc30ebcb094da1875e47e26bbc3af23a1354e1d795989a970ebc9534cf5875e4a12674c3af232d33661d7922e99930ebc88946e1875e1b8265ec3af25b532b61d7922a92e30ebc4b84397875e0e5a2e9c3af0ba532a61d791e6994b0ebc8c94c91875e445a4b3c3af12cd320e1d7911898db0ebc8774c5d875e43b22fbc3af0bed00ae1d7802a98b70ebc26885a109d64fba61fd02b1ffe09ac6c84c3b903a5caa61ad7991de530be0aa815900925bca610c0ad0fde2152604c36915410e2e1c5955d15cd300eabd8b5f16ea12545c24bf7973245c25f7d0f322e1173e2e797109783185caef4ba9823e52025d1d5ab2bee284a5d0d36905e65f525cfc1051c3d2e762c191fb0b6a1bb25cdcdeb1b9a13d469f41a3a6e25c640d190ea97334da41988144972b0ebcaac86b90bde19c4be6424d972a0934afa4b95aefa3c825c9c24b04ae322a5c8cc9f04c6339a5b9c3f704492d5e7f88da104923ec25a2c11b07ee0a341124b39aeea39ca285c54f0a15289e28085a6944b3bb47a082571aad288e6088c130b051bf612d8269206a0c047f8425d8dfa354c180825d1b0d1bf66f1825d1b2d1a1e3438a270dfa124424d8ba28dfb1bf4343c6871446126424e8a2494471a1c51184b1173d289e5d48a27094e2e824e7c0ad199126d67a482631ab526a6a688d7a9347051407646cf875e087c1cb46ab875e009cb4845f38efa0e8a0aec6ab12f5009e013815d03ab070c4d4415d8d9e009e4e2815d1092009a0aec9b5138a02b40e981d5135205744d68027105e287c1b5835d139e26dc0c3978e804f26d49d6802682bb26a40d989a2804f02b40e78027002e07540ae85f3038d2cd6b8f93b51cb92cceb1b8791038d17ce2f985e106461dd2590d76112f52c6e1d786710c6a48ac2fb87490ffd269e3bb89a6962b1554a944b118bb24e7a586c56d26e52c161d781d326012b465688b2a95df16e4b024ad1838658124e0c7b72c2926e64389074935f0d9c00645e795a25f6a243c81d090d0ebe2f383af138226e426194ab0f5f2124b3a43af93725ae41d789b9138255949c887af135d2bae2a293a495a35e0cad88d9895971844c064abf969a2d1c1da8b48955b2c14a2f8ad695271ec442096da94bb297432249858b162612517ca2f14c12a3642a90491ddd2a165c2868d16d51de63bc913e94fb168ca8c423183a608c2535cb2b06ba2d3a1adc36706b62a3a534c42d2c89298eb13903b21aa1c7486446ff8652408481586ff20590ca619487110e0a40ca194c3292045298685f870d0e2e4332517c7070e3a431a516c70b0e2a433250fc1c300190e565368aa3072a297a501c2471a5e13d46bd49ef84be094c73684f51f3d2796135903693c3094c7ce45138f4a144a0c5c18b045e5e3a1e0c5a1078127762a393e4877f0efc2658af492db0efc4b64281a96a0a024eac0e526fd06860bc81a0935726ac4ee8a1f14c628ba064d3ab239a0bc2063c9e1018e0324530462f8af215cc317922a93a727b40e18a24935728b44d58b9d09462e8a4d3c39125951b66a9b86d9021a045c69449a5a206090210fc555043d0fbe1ac83ee93431a7c87691952bc5260e16f835f209525564389090805313ac2a785a30ede4fcc284876b00521ffc3fe93992b02012487685730d6a4b6409c821e91bf27944f889d5106a4c3a46eca8d150a0d7c53e48898cb2206640c8b5706ba2cca40cc36b06ca2c823eac57f0ade11620fac48109060f940fa47ad88a20a023c2d1e7250d1dc63a890de8cb321c400645eb82ce0e4c8cf91ec8b770dac15b4025804a006c00980230a7d163624c84b113dd157e78982ff207d14feab594ee8a37098c7fe45178ce21bb21e0c3bf21c225b426587690781143eb4f887106ce25ea27dd3d10e4113a6b4d949b112d11b626d813087b70c7c1bc958910e100c625880308797126c5bb43c781c65b7a1dbd497221a4c721bfc1971bd10ca637d9024843f1dfc91f41c38b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c2e38a9c8a1f25ec5198a6d0a1e24d44ab858792fe2a1a287c5850ad647544ee8a95093244ac54c4441841a171c02e8401a3a62a821d7c31f0745090e379972b226e471caa483e523323d2202ec20d0b8e01741068243153a0fbc5958a6b135e4462121c05d048608344b783af2236070c53f897b1a16156c54c849927e61e040ac8d3f1d7239d412b84cb0492298439143af841a25bc12181c3075e465488c91750d6a16940f3876f0802161c8af8d04875f1ad40e787b30f6a4a443108ab10fc6352ca828f0f0f4101764b7897b00ba070c9bc405d841a2a7402e8b2b0a1e29aa02ec96f12f62e2454e8b2b00ba0de45a7917516ea1b144028b3e870b073c0ac80472c1e0f04873876f0a9e5a741d787a080bb25bc4bd8b2b17122a7412185a5041a1edc1bb8187088218c42248b7502a20564362805d15921bcc1658e8280bb061c2db80e10732533c162805d0a5e443a121c3850bc6090c9168378816325ec05893788487178c1c280e10b4a083412149c197d2097c6274351830e0e649a44243a31e004c12187b7030e0e643ff8bef06a1178e2d2820d0d6a09bc3fe91930afa178a1c2c5a5041a0e1435a826f22321ff48c9914b0bc74a44b6493fd0a12457a1c2c5a5041a27048bb8385100210b6567801321dd0e168818333034508361068043070a0834417842d0386079c4d78b2a885b25bc216820d12f6178c02593f31a1620bc5178449153a2a8c54c8a95292e24d4486895724fe2a1a530ca2f153a25a449d8961121a525c5608ab515521b148ea8557298528be5178ab7092a2aaa517c4ab09322a9a2f1c20d0096010c265918688bb2b1c3628ab6841b25bc216820d0996100488d8af48803132c2d2896f039e16dc35a916922ea1174534862112f615dc2158e511e1e087c20086ed0dfd10b657c8854841b08342d285e30d6a117c948857f085a28bc3c88802945f0ddc517458792f611245478a9d15462a642c394bc945f073c72881a901c20e8c66c45e3841a4fcc2d281cf21de43e49618a2f0b4a117c2bf85e301b629840154b579f322d5c12b8d8694c305645cc8378945f169494888028bc739440d444499536070c5be420d92de457caa788550ede5414ad7820d004630ba106c96f22be553c42a820d0ede54142d0801d273108360e78e5122be25bcaa788550ede56bc27586210b6e00ac88d8183027a25ec35a917512a6178c8388d4b270a083c10684490dff1bfc517871314c10836aa788550ede2c8435a85b72d0e1f7c558820d048129ae0e18a6b0cb1178e2f1842b19e941c67879070a3cb2a1c5518a3314fe4c3c54751e1830a56ca8eec043025525be268896ea3af18fc2fb51d383862e1a1b1ca8f06c62a828e8cff91b5209247da51cf8b6e4d6c0e7802b00961162635c87118d547362ff83f726c1472e6d38d3f060637aa8e1d56115b5316e0568a7114072e1c0e184ac93bf168426284292aaa316a4d0c54f30151dfe3bd877f195a2ddc401497b953e277c4d043c5909e0f123b9c77312f5090e1218a029383090c4e044078486101a8ccc24323313a2e1218e8a972b090c5ca450b8486142a0c5c18b12f529f653e897a84cf090c1334231846225ea1e0c3c112f50a06140897aa37f4d2c4bd51bba68a25ea1edc24307b51eb63d6897a804b00944bd453f8a7e25ea02fc24300bd28d61218a348477090c11d4919923225ea2e5c5cb12f546c6121955884fb09f44bd4abb957625ea042c243010946a6121930c8bbf177c4bd51a1ad6a25ea5fcc24317f12a0e1218a829363090c4d8519f848650e2579c24315e5466eab6897a9e9b3d344bd4f499e9225ea8cbd31312f53cfe79f897a959f090c567465b8cb625ea8cad7c312f5464e9b1897aa31f090cbca5189aede25ea8bdc243290545de12196d69607090c5815175aade25ea8b4d75912f50d3e121834ea2b3090cb8a5157848659a2683c2431a0d45368e5897aa28b090cb8e513f8486540289ec24326c93b3e767897aa277090cb7c4a3d848628f2898c2432b09175612185d4a237090c9245119ad3e25ea88bd48912f50dee121837aa20b44144bd511584864f82889c2432c4144361219614a217539c4bd5107848658a2881c24328c943e6121932295db090c576485190a225ea87ad51312f543be12194f4a1db090ca8550e3848653da866d44d12f5159e2b3897a9e1b090c78650c784864ec285fc243280d42561219324a083090c8a642e784860b9a62ec24322e92e36121911a96ef31744bd46a18d4225ea34fc69f12f52d0612190e284eb09d44bd41e783ce25ea1bbc37712f509ce139897a84df09bc4bd422d845a25ea115c22b12f508ce119897a8473090c11c469b8d3625ea356c6ad12f51af612186bc8d7f090c35f423f848608fa11ec243047909ee13d897a8d671acc4bd46b18d6225ea0f4c1e912f51a9e353897a8d73090c35c437984860de2114c22912f508be117897a967b568c4bd46b58d6a25ea4d0c76b00f11dce3d987e120811dae54f81bf14a90f164c3859b0a9602b4284876f27e61dac3b989cf0ffa01243da845125b226841e24773815a4f343b994ba80f32e14014882f212a28545c68079275a2dfa03ccae3105e4d0c5b0854128c62ddc1ec85c716da109c54f85930b5a139c1918b8b0f4a01e44048b3d245a2d445a08a5502fe) (ReplayFast.packedGroup 6 0x1b6e37c86e68caf035c356897b015a126435680d70ce21bb405686b510aa1f2431a896d0aaa4cb206bc671004e1bac36d86570fde206c40b8723195e035c9fb449989322dd424e8a12893312c424c8a0e81af035c33c47838ed2438206bc7ef0912009c1be87910f3a1e6c06b875505da39b41e187c88e47122405686b30f0625d404386868dcf538424c8b668caf1b6c37580ad0cae1acc30b860f125a25d232bc6db0dd6009c0568f9f1dda0af4408865709122064391849d025a1b9a40cc499291d20465708add09322b8a3e4c0ad18051e0e35986b118a625d2391c0ad16e91b9e0568a128cf302b42e74657970a06ec52a464f815a27c2318c0ad161d16a63be92c08a8b211cbaf446585860ccc163441b8aaa198426b953b0c9e1a8c34b8fbc870b02b4173c2e716550d8e958841b121e1f2451b4325a236117a173c2e715a6070c53f42e7833a2bba12ac42722a61a14274420d8bf630f2081d7672b8e040c6c741858c361ae205fc05d12de02fc0e18185064a0b9c40e8363041a450c1c2850f2ba209521c2c05d10820b9a106c2e7064a0614106952286c742fc786910324f616a429792e52982548a12ac36304aa40341238fc484ab098412a4363a0de3ed41258ff885cf0c940c280bf038616e402e896f039e0d8c30d86710a1e32a42d287b1251a0de478687ff070a4254173814508c913fe7288069005511961bc846500420d6c53f436380ba5d741928185017e070c02e896f10420e741bc8f0d23fe0d8c14d94ae870b03548f04325830a02fc0e185b900ba25bc1928385073a20741be829b09fe118cbe282f114fe151410780208a8b0df446e8aa113062a3a27fc96f017e070c192805d070a0e7414d837d103a061427f80e32f8a2ae45408a9115120bc44c144ff817e070c54c84b90cad0e160f381cf19b10c960f381cf19b206144b783252f8a0e1402e861103ce073c411881d232a0bc42a280db01aa00acab484f1028a46047dd84ff02b1151602e881d234209bc2a2457f8f2e14ea1c2c05d0f620e741bb88fc85372a8441b8a9e830b0384bbf805d039e03841cf8cc8817f01744b7818501c20e7ca648b85070a02fc14d850f0cf21e4488d975b02b218c214dc05d073e038487986e7039e07a47cf8ca5232e0bbc3c8980e817f01741cf80e1039e169405f86b503ce2ac4115829b1f7102fe02e87b10b4a1b9c0e7857f1006187c65786910e9a02fc55892e5208115fe02e85a5073e038487981cf0c3631b47cf87e722ba43bc8ee844b24f90a6e2bf829a8cf30e7c0e78eed2fae18541bf887100324c9c37e46318ec62df214dc05d073e03840e7829a870b01740c2838524d2548a1c2c05d073e03840e7826f04ea47841c2856f0afe02fc728938312cd0e1607081cf03ce3ee20c2c05d12de06141c2952306fa09bc0c3839d2a0616a4071904a8bc740247ac82991f4116a693d90f30a6e0bcc8e397c4870b01740c2920517e20e142a24465839e39b21c2c46500ba0614903837912de0c94be282f1240a1df40e785b701b603540d38385028a079c0154545a3c2073ca8385199cda04a2232c84100b90a6e05f8cc8841b017440e896f064a5f142d286110b6e0de40c3820d21e649ec179852f2faa090e3e08b02841b42fc5d0418580ba0614420805d030a1ec42d2896f039e171c8d0880127822e1458782cb16364a3400c81b1ab2e2a720c2c1b100ba25bc0c285c7161e08348b7867122861bc41bf8639003221c4ada9046841b06140d8824312de01740c285c703625f5c106840d1561090e02e896f01aa2ac43c186f4830b25bc0c280d50536090c2878ab0853701740e781e7103a33620c2c05d103a073c0c280111991061602e881d29922c3c879896f0362073c0c2802b03ce090c8a18363053618e4378867115610d8e4e88362848719f411e418580ba20740c297172b6506c602e84b901c610a48e3936d0a6e0c942328817103a06c42b7824288cb518c07197d729fa0836106844190e20dfe40c8a9c841b2c3c54e91d3041a2d3a192c42909724db402e85a50f6218c4121c185239d08361b28e371efa0a3c00c405d92de08342e3805d209225ec220824303860fbc1bf83250972038c21491c726da14dc1f2846503ea1bbc8f086792f96473a232d0fd169e0d9401090890426424438e8018864b0dfc121820d0b8e25bc0e18b8900ba41241f7844112f6073c5ba86f301c216a45a783650042010c6648a5301c20d9471b8c6902fe171c2a287a50b5a16641c082b310222cfc4c4880d0a3224945af82dd08ca132c19245a992de0dfc37980e10486070c10685c716ea11045c487a500ba41241f7897b039e061c1cc80d724f621d47dc8a53167e14a4376804b00862034316963316bd0dfe10685c712de25ec12181c31712151402e904907de0dfc84d45458d861b14ad38b74848725bc12186c32b4e156a121c96f12f608342e38243153a15142558499152a46cc54c4545888208342e38a9d154625bc02e9049150e1ddc941898f12762774519450f8c364662121caa3088225bc4bd820d0b8e017482481cf0a1e2a7453685e304861bcc54c84990b5243242a284cb1529090e25c80e3048656922d4c58b0f4a12642d4893512ae299440880c1070249ecaab45e38a6e471c5198a871532151c1c8877709322612287c5c72092)) (q (ReplayFast.packedGroup 6 0x24408d85c08163009c65492870c220cd423a404d9926407c7e690bd017a3732018c04d0062010405886b5015a0df40aa8139128d09f6640870718f900c6026815904fa02c4018845104ea009c10b975b03fa1da47a442c5983a0ef463942bf8b6654fa13ec0b100621144026879504f900c615f80b10d421acc35a86ad00620a0c1398275004e0df418f833b058a32a46ff86112baa1e4495a433b857e02c435986b50d5a00c413a80270f3637fc3ca8818857f013405886a10d661ad43568031050609cc13a8027015a0df418f833b06620cf415f879b09363bb47a4904909de31dc79b8dd71faa40a44ad88ed22c642ca15fc37d063e0a0c01382c51bfe1e4415f42c5815a41246108f371bae3f5481490c52bfa46ac47642bf86fa0cf419d80270b6a32a4aea84ef12b609f6bad8158809b01343cd80b10d5a01343c880270d6630842da843500620a0c1398275070a09f440b8caf301e13bc0a1895b08ea0afc18f82c488eb114c8de42c59caa0b1409f860121ba22648ad84750616375481388ed1fa511d67388d371cfa02448db42c59a9e3b9477c8e571e623cd4794809111da17f48ad88ee857f02c435a837c84fb02c4356804d18421ad413e837c827f430c1858eb0809b02c43598027015a1ab435a804d209237fc1be404d81621a8435986b50d5a09cc13a88dd08a6112c162804d027e17942778753173a050e19d814305dd04fe05888dd08a6114435a86b304ea09cc35686a1058a013409f850d004e3d24b5b8639057e1ba431686390c6a02b4996855509c6049c10b413f8e9a5872026c44b08a611441c280e717fa5cb4b0e874b0b060e1407387490bca2ff401387970c764d0423c8475057e14ec032813f041205bc02683ac858b02c446e844b08a6114435986b504e609d401383850a46039c5fe972d2c3a1d2c2c1863b05820b140308209009a33a41be463b866a0df2291c0b111ba112c22984510d6a09cc13a80270c761d4c3a68751118e0b041628061041608243d0804d225e148c0a1802a8c7702c446e844b08a6114435986b504e6009c7a4961d2d6e0bc424d82c106760cf431d85230f41237605886a10d661ad4018827304ea009c1c28f3718ee3ae418582ff2196416caef92430e9a41c47a496b70c6e18f416048c786620df243acc431d0d215e0ae837c8f7732a43dd8824904732dc7778ee71dc60fdc5e7481b9e9a193476787550f7e0df240cc385015a412461093328ddb153c36ec82f2f6e4122327cfc9286e3f6a073cb351e22039c8344633a8761e8224dc62d0c660b0223fd0af1e4e0c2c75440b18162118223dd22d0b9d10ce219830b1cc634dc9ba8eb087970f2c79a8f090606395a219cdd521864dd47c443cb88f6416417f8eb6837b5f541be40b1837a02c41e54415830e0df2209cf371d720bfc82d40e786163a4a058c6b1004e1fbc7cf87230d3e05741bb87f90fca1fd424d81c3006209d407380b123c9039e32781c3070a02b407380f30826139420a89f711be279a20ac1c32e0202b4088840b082a5bcc5578a8715462a3c8c5844888270e14056841281cf193c0e19701070a02b427086dd01ce104e23f8a8705be2a3a073c5b701ce069421984128dbb428c79183012099193e2db8ea105de008c0c193392a0d126e24d86b1004e1fbc7cf84b386ee129e0568b3f169e0e143768a5311a62e2223fce251b3a3fb482d810708fd126e0de83ca89333cdc798871b1df111ee180830b1d19104e2c18a2318b20c0463a43cb977e0df20dec0ad025f03842e740d78b2a0e141ac875b18ae104a018c12f015a06f401888f9094e215a018c1bd015a035c09780310d4e1a6c0ae84890c9e0f2c01380ad153a0df440883ee879702b401884a7091a283c9128860837b02b406b812f00621ab45b58a0d08e2126c5b39225037a2b6a018c2b700622e8a15bc2b7142612a45c242b7894e129450a4031856e0f2c259803116d90f2e24c83cb14290ade5c28b6b09661262097c0d7004e02b41ac812f08f6195c5b586ad0d661a8454e837d1022412415b447b891202b436e94f108f51b7609780d7091202b436e8b85091e53cc5ba46dd825e035c24480ad06b2057432786610e7e211c40c464f905e231a097c0d70c9e0df440d812f0db9206e13980d70c9e0df4545848910361234a7887c98f922a6240dc6ad2385204665495d28dbb25ec232c39b0b5104be06b8489015a1be423295a9180604bc070846088cb193c1be80d709121b6c072812b04121192327c0d70912009c35a87ef1e7e1c8c25284ab0db605dc0729123154905de0e181b715b5035e408864f02ee1b7406b848912f612c425594f1015a282c40d947f13f1206ebdc89d29023193c06b81770dba02b41ac865720920adc376c0ad1539195e05686b516d5193e0bb86dd01ae12240568657170a12a432794f108fd193e1f794f10c9d195e0bb86dd01ae12944bd417781ae195c37687230ce209cc3428027015a0d641be897b0dae1a9c3938ecf0e5232440bb881110330adc54e481186b220442468a97143e470a408c3591532287c3e4c1b715b905de1be8027015a29c45cb8f0f0cfe11ecaf3855509ce1e843ab874d18b605dc2468a6682ef165c056835916ea2e243d287d912ee4adc0bb817906ae0e64570472382ba25ea376c0ad0dcf1b6c5b5848f16e9) (q (ReplayFast.packedGroup 6 0xa6408f833b077a0a1416a88bf1176453c8ad80a6877b3ebc180864e8677047c01b860d24ad0a6606b804d0d5a09cc1c28d9f1afa0c041428ddd233a371498d88991442376c394833a844f0134139838b044e36446e78d690e6a0a6419dcddf01cf0cec073438b8cc60132113c04d02ba1be401882730d0a02b41c590211eb63e8c39594d7012240b414e86290cde089c4f588b7100e276a1c5c04d04e60e2c1de8299067a039e06b804d0d4e05740188027015a20bc4f5810f07420cdc0738c9502b10ef602686a702ba1be40188273004e02b47c28f4f0e561cd40488f8d1f220a2c337815b13d622dc7d8880711d6188c366438b809a09cc1c58f851e9e1cac39a8f8d1f220a2c19d438b809a09cc14c833b067b1be419e90c51fba1cac048811b2816435219ec6f90e6a1ca47e7941d2181052e026884702950cee026815d006202b4417814b13d50a6614282911f9e1cac7ec414b809a05740a5414387e6050a06bc04d02ba035c143c84708c2052e937837c828717fc97140d781ae01340ae82872b961794230869b0df200c413982750d0a0e1405687910f2a052c5388875053219e408081431dde3564a408f452c161bda14cce5d1cea34fc75f8091006e4dd4afe8e6b114258b443e8cb3022e02d20a5c0ad06b2287c0e195e7170e2e243d2814b2b710a1e06b8791006201340ae86ad01ae11840138f4d0ed23b3c32687570d0a02b41ac82870a0e0a6439f82c5143e19e42628a97154629b454e8a8705e753e454c42c5815a0d6453889eb03862e94adc8b8717122cfc3d287770722058c3ec897711a2255c18e8a1b03de567c5ba42998d0a02b41ac86c30daa0a6453889eb03862e945c38b89167e2dd43d28a1b10b61f6214cc0ad06b2287c5518aa1152e2a742898a9882272b94570883315cd043e4238f048213044c0848c8a8207043c0814149ab8e04940a4428790ae0132073cf1d2555035e2308145009a009c7a6838504ea1ab40ae82730d0a02b41be850701d219342e7813f01ce17e45388b972bce070cadc8b8717121e9406b413f8e6a43d409680d51cd903a63538ecf19221d52058c38b155901360748461009a02c4018827304ea0e141ac813f06fa5f54610897b143e21d49a680e70c2e0a1c209870d058a0a647a242c58ce21bbc37993f707ca471a14cd7e905fe419a143c275009a02c41c28c2101ce185c080887506b2287c09f803104e61e54143829902863afc3838ec68533608c79e4287adb21bcc8e393f6828700ec17f8fb31b4e418c048944f2bf904fe1c287f50fde039a074c4610b6e00c41398275004e02b40a187ef18421e6c1be8611073a061c16285e509de16bca6382ed08ea03a409f82171cda173a0d5d44f21b9050e230804d016200c41398275070a06ac14c82c50ea21d4c1798143050e3bbc1858fe682870b1427787510062050a179c461058a1d4c3a8838504ea02c402681ab053200c41398bfb1cea0a1c0a1c33102860df45d583a303521fe435a9638850f0e141ac847f104e0a1c50f8a6c858b5adc9b482f28357490c3a68a312d6e06aa14ccf031d0e0c2c81e40bd9e0640f41808ff6809b009c0ac854f009a1fd435a86b10fde1a7c9f98f0f009249343d0404d82b2153c13980ad06fa0a640268c212faa51ba026c1590a9e0a641be8ceb004e02f42b7813b19d24a24020804c8533056499d90df272e16842d740bd85320df4058803104ea0e140568359009a51bc2e7926f143e04c4094897b2c86038c5398f4520ce0c0486d404d86fa05642a784eb09e633ac058803104e609d405683590f0e140c3ca8217040252c431c84352c0e0b149c69329143e01341de80bc853302b42e7808724ee33ac0138041005604e410a837d02b209d405682990bf21df4a3794bf01c6049c60188188533021c93b8ceb004e01040158139042a0df40ac854f09d602c405687870a020a6419b84610b6e49bca5f8fbb134211d44bd80e32302589c60190c8853302b4875946e814f029ca0741778a425cb43d0413fa8260802058c0b106fa02b4058903328dd02c64178031004e1fd43f287f906ee1ad4358869f02ee3cfc6548827016218b4b9f8abb0742050c5d59639035102c609f80b10fea0ddc01386b10d3e05dc654829914aa20bc0188275070a17e45bf814f06760f2c72b95f908650cee0569422827f1fd40588275070a04fc14cc82f004e1ac434f817719521fd431941778d3e1ac43fa80b1105e09d401383850e463c3c0bb87a10a9e056409fc13f1f821c6473f902f06163bea09fc82f0e3e1c6c09f849882ef02b40188ac90e460ddc05882731dfa05dc38f870b1fa20a141058f8682ef3bf41d1820b0bc61c248078f5f05323e9a0a5c38506b21d6c2c885f0816320bc05680b10296412436e86ed0a42155426d877d0b6a02b41be85a70c225d7419a926b2c0d052e0588177067620bc05685cf015a2a741c28a5302961a7c1bb803104ea009c2538b3f1e7e1d7c0b1833d16fa01ac043817516bd0cee34f80b102ee20bc0188275004e0e14056833b153e4de479f8a870ebe1e0451981631536173c19e806b010e05d454a433d825247dc15d86f10caa085a19dc1c1038606dc51d4177815a4fd432b8177152d02c641780ad0d6a1acc35090490b6a009c787837d0162581cb9f88a6817b2a347818d591e8a) (ReplayFast.packedGroup 6 0x24408b940a81d31e44053804d0d4e1a6c0ae8273004e043c0744067809a1a9c01380671e3a5e9a05cca1114160ed4506406780ce01340138f4d014e035c105863280cf0024053800101ae013435386ad0df200c4139827506b220bc39a87310e521e74104806704024e34311863d265259ec50f91c901723cc46a88ee717523ce205cc13b01723b9479985f5198104ee6ab8d551a9a351c6a185fd0e8e19bc1d581cd15e102e60a1811f1dc650447964009814e000402686f904e609d46a28edd1de2072c05c8f030e6a1cc43948ef91df63bfc312866f02763c042fe8747041232e41fc811915e2190c004894f10e630b209dc275000202e43c88f028173000413a804d01721cac77c87271df6029c34d815d006202b41048cb907f2043c4598bce821f029c31c804d01ae1a9c013810f1e3902e64178273014e0134353869b02ba009c05c80e9837a1eea05cc275006201340ae80d70002029c1398edd1dfe301c60280ad13d60a8c1508dfb1dea01841d381a7040250ec0ee40a7814e0004026815d0df209cc13a837d063e02e477d8ed71aa23b9c142811b22ca23b2073cca92c0d02c6652882c814f035c32080b12876029a058c7972e5a035c02686a70d5a05740188027015a1e4405885b51e0a052c1d08337066a60345138c950b064ecc9c440b180020e141ac80d7028e1d5c02680271e9a1e4418888cb12fa5cb4356815d006209d434280ad042e0104b07815924ee055433f81391d9e02c42e7946f247a06a416280bda3023eea058c04d02ba00c413982750d0a0d6476d8eef1e061f4c1428a410c61029e02680271e9a190400080d70d4e1ab40ae86f904e609d43d087350e5202f410b80a7010e02c48e4837d01d2188c32185fd0bfe3cba05ec6410002035c02686f904e609d410b80a7016219241f6928a816324c446280b11db23bac7998d55050a30e2058c0b11daa3b2c5d48d40816324c4462894922b61f2c89c82911a8630e477240a79e023b747668eff0bfa189c5109140800309d405386410002085c00080b1014e035c02686f900620e1403386010402188c95c86431296226ca07813a80cf1a9c34d802700ce019491c81ff1d9e4ad42b990708003082406b80410002029c02686f904e60e1405e82270602039c14c862726ea368c6ba866f139646341f6928f1a3d0a667b68f4b0532357a073c0a7017a02c432080d7009a1ab437c80270e521cac0738d5f1ece0cec7a685f929be3d92073c04d01621ca405e8273070a104c6ba80e729a9089e05380bd01ae02c402686a70d5a1be413982270e521cac1de84131b0637ac073c28501cd104e053804d0df24dd21dec0a7017a02c432080d7009a1ab437c80271ade3e2419d8f4d0bf2537c7c14227844e3d4c6b78f97053302441de95fc844f180411381e1281e372c6c191c907da272a113c627290d02f605880a70c0209cc1c280bd05320c047d48d972072089c7b042998c023d547f98d871f32089e5108899281d02f605880a70c82035c02686a70d5a057413a8027070a02b43948f1d017a2e5c7a685f90f42537c2aa92f7044d000602680a705321cd40ae837d0162180406b86a70d5a1be413980271e9a03a431186430262082404391c900010a6602680b1014e190406b80271e9a18ca09dcc9d06023232058c04d01ae1ab48ce80a70c020a6405888a3126204ea19ed01f07e640a214cc33d01ae0134356919d014e180437c82730532104c31186390c8625244a5915b1136503c86e8d7b25663722209c04d004e3b3c3b4815901ad043e0268027021d0ef68d5815a85330784451893101ae0a64053433d81ae029c139804d0d5a467400082998c0204ea000c6011292252c3e5889b03c2503c86e80b11aca35ec000862711ed04ee02686f9004e190c311810f9d9e1da40ac40b183c2503c6c640a7814e082c02686f904e60e14058810f06023f6c8178ddd0276430c39590d32902045c1048d108277029c10580b1070a043c1808ddd205e09cc7ed80d7009a1ab437c8027023e0ceca4090b721a6537c39486390cfe3b3a087c0b1014e082c06b804d0d4e1ab437c8273004e41846cf8fef1f5e182c01b809121ba22648ad815b20be1ca4395810f23923d34be3410fa0ae367c829833b1fdd02c6b9680a7041601340188273004e0a64058806700ca07fc76787490afd02c61398031014e082c14c972d0162149c29c938c8163029c02686a702ba00c413980b1037a0804087863927b9043e01383a1021d02c61398031014e082c14c80d70eae0134356815d0d0a04ec05883a727f608043c882c50e7e40c46ef8489067904ee104972d0eae013435386ad0d36057437c803104e61a1401394fb19221e443cb8639271a4ca416290d52062344c6ef85f51fb902c6139804d02ba02c420a835706f902c61398031014e082c14c80d704120134356919d2e5a0ef405883570276080431e879729450ef637c900b213e33fc3068416853316dc2da85730aea0e9c1ab944718e1029e05c80a6844f40741808fea817301340ae80270f2a206a053c22701ae01343568273070a02b40538fef1b223e8c1808037012240bc8ce90170872078452d88a107da21f45b584710171029e11380d7009a1ab437c8385014e3da46b483011f1e467419d8f80814f089c06b804d0d4e1ab437c8273070a)))) (q (q (ReplayFast.packedGroup 6 0x558c028808d10121b2c0178941019a05948f4464f8cfa1ce22bcc5790ad2187cb0687911001094e12984eb0c9e4a9233dc67b17ae2f9c1308bd28cf719ec61b8c408cf7097c1358c4a8a431ccc9e942898512291408680512fd622d2129c52b0a42083c108841e807b00f41298bd7048e2f4a129c25304923102337caa106be2a3a32bc1c3170e2cac9648b7c8c9f15ec2bc85770a5e15a448d85cf28de132c48f81a901b6473a326c11516e60b2c20b462f8c5e3de20e5ccad22ad07260e481cb039a3d2a258c4a5096227b2324d78b0492097c7db45e38bc62782321ce6f1b3518ee31d8d5a8c7b5e2c1238d7a8c6b18d46c045d59afa17546d7463b9aba091c6b046359b2a091c6d946338c66091c6d787071b6518ce6c087071af918c68e885e31b1517662ec8a29156518be5e98259178d182e7fe82651df11816438909c8b8309646a6424d849a17047778265208d17e60e385728beb1e7c5d5853a8be3035c43045e384be091c6bc40efa6d203bc66441a3a2064564b8b8b8d034516362f1858d093a2ada192d103085a0c922f4d0eb2e2e39422f1c58d13e1176651480af13e9175e33b861b0d7d17561238d908b8309346c24239a20644348b682388b4f2e7c6cb4591803227946cc457f8e66181a05bc0b714fd15ce53f80b705ce57cc500448d891a48ea294c099159d092e1258c908a4f4d3c9c4827e8a47319c93684428a270574331884d0e71143642091a089db2124955449b923e541c73640898b36022220dc84d083512661ce8ba088ff20cc4c240c78202031a238c4d1123110ce9eb827e849717a412544178066473220ac48b2ed105b61b38c0880d305b40344413892a496a1dec28f13910e2e2ea800083271d4c0c941bd83a606f21abc5a31525062e1bb818a86771cb44cf432b9ae609ea189c8432c3e570216cc5ab0f250b163588aba84f30acc13c42a394e625ea150d535254a181a09fc3b5027d0a762a980ad139e1ff490687b31d810a662b6979a84eb0e9c94c421d971e08745514257ad5629b2125c5e50bb25482113c36d06ce2cba10ec5bb1661064e1a587c282132a5c1b58b6e820716ec56940a380ae2c12027c103009e028c0848ca28293079c21b40078206001c08481931945040e0818148841710a43528d5283ff50b463141f99ba209846c741dd8d6a116a09acce906a9028e0c99767009d00b6016952280eb44d44568931115621cc31380530bfe0fdc78d86452a1201ca016c2110406175410590f9008600b400990950c3e1f8c3f587f706f207740518e811eba072403a94db06663fc48068313026a07e203ac7eb00e9028e3f580a300eb317403a40a38146187c84a90f9002600b4021820b0baa080c10887e30fd61fdc1bc81dd2236536c19981ff0f020e120ffcbf317ea39ec72f8e7f0f82030c141823c8147187c84a90f9002600b4021820b0baa080c10887e30fd61fdc1bc81dd039e338466f8b9319ce028c665870f2206089c472897a83bb446c1c281cf03ba536c0ff824b04c62e4410e8c97190a1c3c3409103044e0a72125c781196107fe88d81dd06660e140e7824b04ae045c0ff8275051a0a6489a8b730f9642ec45d871b05b10a661c287811d7509d61c287811ccd095e6de8de51b8e35ac6ec871b0bfe0fdc313828d14b9092e12582570b061f04581822704c60a84389829912f609d469a42a19bbe34e438a829d84ea25ea14cc28304c61c4c061897b1a5a09d639c86d71b42589212bc26317c62f7c5e58e9d17b5092e1318bdd179a2f8474e8be4843b2ebc5d8858281472ee45db858280eb084410185d521f2010c016911b03ba01d45ab94d10146095c4da8605087a3eac7d18ccb0c4e57fc38783f717d9028e2ea911b00ea53441d581cd0422080c87c8043005a0e1484a8b391f4a33847ae902b026a02441fb80530c4e17fc0fc886301460b8c89a821d0bad077612582630492077408b8cd4849709cc13a8715049509d66bf8c991b8e35ac6ec828507ee17fc313871b14b9092e12589b5135235f464480c3227a4732139cd8504963792113c6812082440c654832a83275d9c0c941dd849253447eb8fe31ea2077466a41f9a1f2010c88d807519c240647ae902b00a607e42ff83f7014508360c38378841702b4276837883ff42ac68090a1214e3dfc0eec71b239906f6316862e80eb446c6c68d930c0a43e40218c8b212a34c401683852a461fac6cc8211040636446ae83f70e1e014c106894b129e23c44398074834f25b43c1967d1599052e78691a882873254918413f891642ca087c35b163e0d8453f40e9967e070c54340d79426070c4f440a788e619ea026cc6f18e214ea004c3a10dc20e92000c461014e01340ae800100122fdc1be40a780024cec004c46104e601340ae837d004e0024056838b04ea43ac9b485290a721e8409f85ce80cf40e47d4829d1ec100c67a982911fc90026026815d118e0006000803104e609d400480670b6e16d42b98575074e0d5ca238c0e80130024053800101ae013437c827304ea009c277803d2c922ecc5e38ecf022e18e4a408c1880cf0024053800101ae0134356815d0df200c41398275015a019c8ce87970f221e5410480e9028618e4b19810f1045050e0138ecf040219fc91c410f821e27ac5e7828b1e7204ee79683f71985043e6ac8cc51e8a) (q (ReplayFast.packedGroup 6 0xf5c16e81ef00d2062c0a28149005505861fd86cd0df212cc82440fd8cfa08c478797b2816702cc0b083fb0d9a27142e28ae10df2412441780fd16fa09b415b80010b990ade1fd86cd105e1be482480b3056d03f62a793f30b46142444a80fd00920f4425387fd0ee61ffa136c6cd07f602cc4e286f9209220bc1368555056e1a7c358838c856f12cc3fe426d8d9a0fec529814d09e605842a08b5f079e148c38a870f02b239fc8bc8e7a816705842a083fb0d9a27142e28ae10df24124417868d07b602cc5a7889516fa09b42aa8a5308862d7a136c3fb0d9a09b450e8b2a84db0fec366882f0df241244e285c515c20f6c5a7889516fa05842a080b30d1a0adc5c48359070a05442918b5f06c222e446b8667167e1e843bb853914a60564a678163161e173c16586c7072243ac1e3826d063644741808ec486c302cc2cb8891121615849d7416186c21be41fd90490d9a20bc0b09119094d05861fd86cd07960584217c1bf14a50f2e1b0838507f61b3441786f9209227142e28ae1146a22545be81510b4a1edc3fd82b700ba10bc22581590796395c69b8339049e39c2217c5c507f61b3457086f920921a744e286af1e1e08341c28a350b4a16dc41794c11aee19540bb42b787f61b345c485c515c21be482482b706c20e142178c03174610a48e391750a56530451a442f870a1c244e2882f085e44645a7880501d110be4178555070a169451a87b70ff61abc34e838d9e1e0e3215bc4890b8a0fec3668ae10df24124417854109420adc2478b5f16ea44ac2b5857d2f6210bc3fd8001132e3a42366c5c50386216207ed3f30a9e4f3407e87b7094d1aee0d98a528b9b065c43845c587f651ca1b0c6f907f641242d2882f10e21ff43ff86b50f6e0d844eb81b08a830fec5028b6a87f720bc2e2862f26860c8c2a9882f0b8a18bc2e683fb098617221fdc6f92d260c8c35d8553105e171431797c10d9a0ed425085410b261b745c78b7b0d125bac21383d907f51b761da84a110622de48da83d90d8a24444b988ff0e1e26ca2e2c6f9064606fc2e246bb8d762e0a36ad1930d6a4a42369c7812e711b365b8883116dd110e1da844324da4872340d66d2b26181a337c0052909197e32f8f2505fa3c1a32fc30705f2414232ec1cf03a609fa324d52d0b05182e3058d8e8c7b43fc4138671195118be0ff80d781ae0c8c317816113d2070c50b85bb140118be00e80d68beb192431e44f7a40213da2f8c7b7222515b62c0915689ef27a40578a9682c3058450c423783a608dc40844ed99522092260c0272a463dcc1bc435fa0ca0c0c761429586f620a20a1c33106f104261fb894b129e23c443995ff015e54f2062c5ff0bfa17ec85c40b989b21d0200ec5530efa2124260820f2be2166c2ce92a5052a0b642b684ed265e5d7c2b48143021202b42da8ab10566448427b952f003a044450b8a151402283405c868906d641ea00ec29505b257c42b684ed0b3621240568ab102125d7c15981430b3a1304952801d269a0d7c93780c489ef0acc23e809922cd03169a68a9f154229b452f89e9152e12a434480c523e6408a1afca7f1562509c3ca820f0cde335c1af8d8889830a54219c0ad0c0d0d7e8008fff1c2629dc7fd42d9815a0b6214ad5f1021215b44bc84ec840f3fec66b8fff1e363d5a0b3c62f1ef2097c1328c0482874ba40848849064600740a1929528c657c42b6816682cb0a5421941438f5e1354424861109da1b0c26085532f823b84191810902ca081c0a181b306be2932260c4c110922eb2260d6c70981081e1038ada89830424191801d02cf13b4be2816686bf06cc9a18a5114ae292cb758a4e85b3167cba9416796221dd20b2ca95152e2a8454f8a9b2dd62a620a1d07915c50076af7894d004e0424424877d0aa602b42da81430422195432e865f194a3ec414a8d4b02ce13bc8ae82ef0bea007401183eb07924eec0b242958cfa19c413f4167ad32212401395ef0caa19747d8865f042225340848553015a352c378915d27760d040b2d7b704fd050e33395ee8213050c2b981670212551c424877d0aa602b448392c72be628444ec8159029e02e474b4143804e050c0b2416782ce04242a980270ae60c4c1b58fc682cf0424af989e882131df448388490aa6551c0b292c7183602b40b381090a0e15ccbd381592c4a1b0cae193ab053a3a5c7518e89157e0a5416f81bf148d0a761af836b151d0426bd381090e562bea084d6bd0202306ca2097a70d8603ec424975d070215cc0b387c50efa241c2a9954702ca4b1c37c80ad100e04240ac829c821338a471f8d291c8a10f4084429d815a16e441e899511e60a541b58def1c623484715815112790a5654c8a9715360d8c54a4167920e0594aa38c1b0aa6009c2b997a7062658943618b8116f22d8cb4d8b6e82cb551c424877d0b365994ba88027192905862f8880702c20c8c3694161905e4eb441796751422139c0b28a172a8e28342d684890982134c5078a0b0172109c1b1854110121b2c4ff829d02c2059c4fc89e905b2243414a896314120304b4742d98b2a5c0a14ec54109ce16548f482d9122e13da0b3c167140d0596aa38a0d1332266c37c80ad0b7220bc4ce87c515ee484414e8a79107e12242608a0b0eae284405c89911326283c2a091ef259e139c4408917123a243448089632562) (ReplayFast.packedGroup 6 0x5abcb7490f90c3e1afc0098ab10e7208f411f82b323ea486a1c3c8532a8e02b426c820f02560e1c55890bf0e790e1e30d86bf0cc6561a1b2c22703b508e630b83608313008c8818239171a06242c143618cee1ae21afc0c30b210d3e80f825f1b990cfe42187fc814b02944bd4339863a0a7a15ecaa3150e0e4c52f4063804e00cc15882bd0e722544901878d24be018c29d431dae02070c0748b89070e2d3a18dc56f13750c5e3fc917c862320bcbae4303803a173a179c2f3105e00749028b8b2d2e2d445c2837d10e20d9414d42f3a40a0bcc41b830315ca070c5504303906e5182179c82f2d2e48141be801d240a20bcb4b844081a71a9478240d181a2001406940758df6400c135807485c7097c64c42e184c209ac64542db903a1bca15bd00121161c1c84942a3859e048a145c5d52f0e5e3213cc63304921c1c12f8fbe84df4a9448d915e84db47442f1863084bb1c4438e90008347010c877416b84821bd490a403380661182084c52b09de475a019c033015a0df423d80332a4600041be816b004e02b41ac882f0b9e582c4238a1f03463364199810903362a5c4b7832a82130df401380ad0b9e548cb058359143e068c66c8333070200045628b0f158e2adc59f87a50eee0424107832a821302b42e79553152e49c408441a38b9e1ee40409553152e066c5628b0f158e2adc59f96cf1555066e0748a6d05e62a8a0c5d51f0f562d4a0b5c033015a21540b5818a832b0e14056964a831717b41be416b815a00cc42a877d0f36066c0b5837d2a4644cc2e785bd004e038406a80e32f8a1264137818a826f02b409b80e3032904de2c681370961066e056803310aa476c1be4195804e02b460183c10db5062e7368216821348f4555403382122104019882f06ee4792084c82f0212070442083ee821302b4062c25128e228ea059c1c3153501de6c38d97060634c203ac6fb1b2900ce1bc86790fe200cc1998461245a068a019c0330cf21fbc3f880ad06b220bc426884112f61a34a37922d143e2a5caa4805d0de60a8c03b40338fde1fac1c2803300ea0de4059833904b902ce1c2807500661fbc3f5818b032a0c0476f813d02b230bc27e93f280eb1fbc019832b06f200cc3f78c15182e1f7c3f880ad016600d694085ce806719e4080826d22361fbc1078203006a364c6b58dc71932105c01982cb00e900d61bc87eb0fde446c1368679041e04a40138385015a09e40628333067200d40238cd928dd031688d80c5033653440848ce084f30de410187ef0fbe1fc43f580ad184a309c7ae819b2ce202ca136c7eb0fde1e6c6ec827904da046c81542799682011c3f7879b1bb231e463d87df0fe21fac01380ad2056066c1a783330bd251ba136cdd9223642d486783852eee3aec27a830314224174107902b0252066c04c94da83e70e74136838501aa036c01381e7005613c40f493fb034a208440e838101c6075c00e8807020216dc05f837d24ea1f143af93cf02b2051416e82f12f8a1be43318313041e14f4b1281f31d7e32cc73584171d5d09ce4458e7483e70e141ac962504a203a441c830d125e232446688c111a207cc16d8317253639fc20b8e7a84db0de440e801d284e179c087887084d300745a742519466070c529424faf522a6a0c5ca250316093c1348fe0806300c414582851f2d018e031840508ee0faa121d1f708d908c6654882c80e305ac944404f8256013c317402f805e01c2106d36928dd07362b98b2c81873d0c11882731bca07341308de91b6e42fc5f8802d1a52370488d820d0526373434886151bbe083c1018c9f018635c2118c26304be092484b8fe3070a00b486c8231008e580c1af423184c6446c85d86910c2a434410782031a2e19347ca41cd9e8609cc6f287010cd609846db802d223637ac6e686030756083434885dd0c2a586c6ef8da70c4a07343a38af0841b0e140239603239507c625a801d285107be0e987f70dc248143f18377229609e20edc06900190766113816d14fd00d60ec8211040607c401a81ef1a2a433c7c990b903b642a20f8cebb1d5a3a9c6588b451ccd07be01a830320aa41747b5904f19da076e146807483b340d474083031fe1066e1248263033506560ca824f1fc20c2c739410987ee189c084864683373f8488d8fcb0c12083c66a80390422080c7eb8f511f4a0fdc313807502120b2c322419583160c2c69d82511a5d062e6c182511bc505a678d8f6282c316c4a0d415187ee17fcb2781f0825f037443040a5814a20d40348aa281670ccc19c833f0485029654e80698df20fec82480b30d9a2cac034876f16fa1d5c4e389c317122cfc0978b0f0d8e294c1c8877706ce05442c984e70b5a150ca8b8163061e245c49082e105c623444ab8923119e224c0b4831d102a18ac18885630f52076c0ec819b014a493a097c5c507f61b345708069165628741068a35073206b41fd86cd0b8a04bc570406987f61b345c48069000202cc37c90490fc217145708a6b232e2c3c36386b50a8221c434f86850ede2df43b38757138a294c0ac9517122e24744ab8909167e1ddc1c88815032e15646a58719032901a636683fb0df241240598b2b0ede2df40a884e70eae2e242d689c50b8a2b8452981590a86545c48b892111a221ac0b08a6b0f6e465c5878b3f0eee058c94d839112460c6cb0b85cf00d6))) (q (ReplayFast.packedGroup 6 0x261c37e41d78002181a033c0010c0e0004033800103ae1be408082110406422c7bb841720f648f48b041f38002422c20b911b20f507be172946e83af00044b78606832b48dc83d417b8002101a068c19f01a1050e0008143277105de1b4897a82eb14a409641438002182c12c825f1a9d042677c82f91fd902b62968108812b00043ce822280db0a74bcf4067841e33da031c2031eed002605282f3004e00240008871014a0d5c0318a7f153e2a3c07482df275605643c087951d1e1c6c73b4063838606dc56b835d15a500ce000887106fe0a6c0db802d8536070c571883715c900060568095005a029404a83110702201c03381d7070a02b41ac8461073a0e7c1be87c50ebe000436981c31386271c13d8b3f169e2c3c5be883b032a05fc2c98543061e2654186875d0eb2232446888d921d208843bc4001815a2a740008095062200cc30892ab08c20e741cf837d0ebe019c05685cf017e05d4013838506b221745578a9b150e2a3c3c082df061e1d5c3fd856b03e63d02000c02d00ce00cc000861b172a0004033803300c60a54863924680c700041bc80670c3616d4013803307360e7419a80632d820c5c07340638b6a00b41c5800106f6019c877801500c6457410880430c36009c51e8cbd291a013c0bb847480c700cca6682ef0662491a016c067004e00cc0bd80010c3600b403181431e0900b6143806702f60004877802d0a1601b20bdc0630c2252843618acb02f6009c1c280ad08c20e74128837d194e559c3af878103de070c4f141ef806602b45ba8b5f16d613a45be4177806614b40bb406783de018a018c03100cd050e013814310cd07be144817503dd0a2601980ad2fa20de213dc0ad14a5025604a846100660e14031926f0f020df204ac461033a0ccc000867905d205d4019817b00c61df4937839f0c2220941be875f02b23b0c73a8cb31d0e02546fb81f304f5025604a828884e709ccbe44363a5620cde9518aea866702b4a378379006649bc031431b9ca252fa13dc175006609ea174c1750066083c13dc80f03df000413d41a7a84e06bc159977882fb2e140e18a9e82eb069c0be837705d2118403185b702ea4ab4a1386f503de0274b8d42e982fa1184934806282fb05f41be4245ad021c6c516407180e243548688701206106ae01b81aa834f0de40bec33302f700ccbae806282eb000401980632eba18443be833325560df433e942705660c6c12083a100460bbc8ae97f70d5504de29886370ba501c686b90370df61c4c81d4063815a173c036854f08c2009c01980ad06b205d40e18aa300c62254a918a71154200042c580712a762a5409b8a9715d624d449b88af05d21d5c0bd8a6d01c2533c1cc9805233505ee4ab81c30b0d04de000818709d616dc01380332c56168426889df1632172a038c46102ea070c5518033004e01b4031889515421e942c580ad14e209442a385b706b22a7c09b8a970b42069c0388a950eae22c48ea413784e21b04774407188c205d40e18a9f0066009c0368063112a2a84a918187154602b412885470a9e43949cc8071299e29b454387770722083423f9507066e04da031c46102ea070c03680ad00c602948f2406386fa00cc1bc80010ede168c3fd87b3004e25c4031417580da02b41ac8a9d071a0032036c0ad0b9e11841e081c3015a0914052803300da0eac5af406d815a0914052866308c20f040e18b7d006601b4a918b8700025b8439c84d1098a1b0c5cb836316e901b60568245014a198c23082510782070c5be854309ce2e242d68385138e270cb1286f90f8a5eac41f8b6b1322319c07489210c96058c3bb88d3112621940ba8b4f2b1e0f74036817d02f50f061c29625015a09140528461006629c454d8a9d0cc619e4bd58a9707822a5424f82552c162a621e0c033075754ec1c59302848b0eac1ac8461143e05640198385015a173c1288a9b154653a455091e5150e0ddc9168a6d07223aa41998e871cea091413982031cb90eaeb1283848337066c54b438d815a00cc052846101d2130400086630e82018c1be8a71038611ec2e78b89170e2c3c268960b2a761ddc3d2839116d62dd49388b5e80c716dc26080010a9e009c01988950a121dbc2d18c2f0f42483403893692a0e018c2f943878b720074006436980d215740348aa0853b0a744f98aa0839317942ee8cad167905b67fe94c5200501de2f085ef0d6e197202fc05f0aa6488a02fc07710a615ccaa38553015a017c27981c90c0e3a2c33b95cb0d7e4f1c9f6875b06d257cc3b8816d0bb249821b4c077015a181caa381c90cee1afc2b9805f1d1613ccae593c70eb618640b696ef2be617620e4c077015a59ba02fc0772a8e009c05681c91d16017c1b486190bee19dcb37436980ee02b4b379547039201dc42985730aa602b433b86bf0c2e4fb4a5d8b6906d24f1c1c38771071a02bcb82438d9a920c2c6994387aa8e2da42b980ad2be628440579260839310cc03bc8530aa62bcc331838d00ee186c39c80b9041e02b455890bf02b207221b4c3691701072688d8af3015a1d8c0888a1080ef214c2a9866315e60e343d08203223615ccaa38027015a26c43488f0f002a0e1c33496b1072619dc5ea828b13de07242fe8a1116d202bc03b863b0c861d1c4df83ab0ce218d21d5c6291256451a1c9c64f15610e365799547015a) (q (ReplayFast.packedGroup 6 0x1d2c004946f062206741ce802d06b61432004d46f105e0a6c12787d9152e4ab43618311073a00243a68a330b9e090c496963d152a06a4ac586828487199c10a82428fb3070ca37424f8ebe093a14dc74b0fb220bc3ef926f15ca06dc14d47df80da1d2a3ecc36b053500ce019882f2fa11f4e21e826b04c617f231ec0c31b3107263de863c800300040e4416d800205b20e8c00103a109e6000827886bf00041af4075800201d21c9c001072501de00080768af300042bc403d800200f2302c0010c091f06000895485170004145468180021a020b2c00102c9059e00081668beb00042fa46498002192236ac0010da91eee0008bd08bf300042fc424d8002093232bc0010cad15fe000857e829300040a4450d80021432293c0010a4d09d600082748533000414c4135800204d23dcc00126551ece00091fe8f5f00048c747ad800231aa3d4c001208d1e4e000954c84db0004136476380021d8a3c6c001232d1e0e0008a6a8eff00043bf435180020d423bcc001187d1dd60008c348ee700045994771800226e23b4c00114f9099e000826681930004064428180020a0200cc00100311d9e00088888ebb00048df4759800246ea3a9c001143910de00084368ea300043d640258002009229fc0010a7d196600086588e9b00044fd4471800211c23a5c00110e1008600080208e93000441544478002111a3a0c0012819179e00085e68e7b0004979472d80025e3a393c00123111c8e0008f1e8e3f00049e3434d80020d3238ac00122991c3e0008ab08e1700049724709800229e237ec0011ef51bde0009142838f00040e346f1800258da376c00122291ba600090fa8dc3000494f46dd800255aa36dc0012a1d1b4e0008bc88d9b000486645678002159a360c00127891afe00092fc8d57000447e469d800247d234ac0011cb119ee0008c828cf300046b0466b80022f5a334c0011b5d19760008c608c9f00047ba464d80023c62323c0011b69190e00090868c770004632463580021ffa319c00120d918c600090728c5700046d4462980023dba312c0011b55188e0008e2a8c1700048354609800241fa303c00119e1180e0008fb68bfb00047fd45f780023dc22f9c00120ed17be0008c5e8bc7000440145e180021ff22eec001100117660008e2c8bab000483e45d3800242122e6c0012005172e0008cf88b8f000484c45c5800242322dec0011b651646000909a8b1b0004719458780023a7a2bec0011815158e0008f208ac300046a4455f80023c522aec0011e2515660008d328a830004822453d800239e2296c001208514ae0008ff88a4700046f7451b80023a8a285c001207d13f60008e9889d300045dd44c1800259b21a9c00106a512ce0008fe88963000467744a78002420224fc0011ffd1266000908e88ff0004802447980023d5a236c0011de511860008ffc888700046d644418002323a219c0011e2d101e0008cf2880b000474d43ef800238321f5c001198d0fa60008e6087bb00046c443db8002335a1e8c0011c450f2e0008e34878f000471743c1800234821aac00106a90ef60008fc2876f00047cd43ab800233321d0c0011c250e360008db6871700048444385800242421c1c0011ef90df60008cfa86f7000484e4379800238da1bbc001200d0d6612f826300510616000818522de19cc33a8bd1007a160a1abc2e119c1081e00080290d1a0cd4389820683f300040fc851b1b5907e613581f8867f408c12f8dd086771a2c0144245800219ea038c24500e10cd60008daf04c630fa199c001195a31b48ff433196be070c54a431783862dd2187c5550ca61d0a186c4292b6d0bce19185ce85d30004b3742b780020adc2af8e94856f0adc72982fb1e0d0ade1828ba680cb0fa429d80650c7d0a860e183b715350a5653f81c316550a26313914f13fa57a48d14287800230c213fc00118621ab213dd5d1038603a45878383169d09761ce8fb8844309046549132832b000419f4029832a00a431741f7811a01541479425157906560009001044200040fb9001032a424c6d88ab1020e5d3c7184221824233da0fbc0011b62047484141f3800218e44af827e832b00040668cf7200204840eb86c30422080c84582b71eee0a44a2184170f9641ec45d804b0c421a4416a40cd841e075a033c1150c5d00a600080290c0d018e00e8176805300041018f7700024004031909300ce00040148e3100c6424ca1a87cb1176083c108800119ee00a4718900100c6424c14b81010199019e38582b70f36425a031c00103ae018c0008067032a085467b40678002019c55840cd800240040f982d480cf00048458001200200a47188abd1156220c147805500ce04046d8808d077a0334231819f20de0acc379881d003a1bf20cac06b025200a6000806702024004014812719ee2ac40ca822112be2ed485f8479081a188c8378f7700a60a340fb42218002181c1108211056d088603382a90442065600080291562181c0938cf72002019c08086fd212e4eb42dc826f20f60654849870b003a01e20cac001212e0cec2de908b1eee1c6c20b402980020654841802904ba1e6c8454029832a20bc033810100520aa2110c82f00ce0404014c5b9003a00a20cac0012106400403386fd212e08842e393430e3e0a840ca8b7e84470a4434a82d5000a29bc45f42218002) (ReplayFast.packedGroup 6 0xb1416e824d09be55d414a95f90f0209ca126c7b1003a4aac0ca86c304ba04fc36f80270dca1c8c05e926902961ac43be8397058a5d7c18f84c123220f220a5c7b125561b7c372872300120c7c0a58e910c36093212ed2690f6202f418f85b50a1a02fc11d82e8827f07140be800905b21b6c0fc84db2e0e04fc5be40bd817a097454781c304d1097600e92070801071618b8a98817b0c0c05e870b073a1ef4283922d0bda038ca6386aa817b09a40e1837b038a2a3c16c85b900120e742d4817d0b16475449b864b03861df45198a7f25262a6c2a780bd0dda17b205ec70b2b8a49bc3be86f7073a061c3de8229045e4e74198839d0dba061c05e825c838b16e406b81c504a10dee28381c3151d0d6e38782e906a3186c35b433f8a5620741bb43318102079cbfe43258e16531c3de86aa83e70aec0f942d994960cfc5058331064a2a541a88b6306f62d6416c8ad928c62d6c1ad8b5d09d6166cb6a93ad16c220bc43f851516ca22745a3435b86f62d64192833f14160b6456c946316b6109c54a835116c61664273835b16ca1e94af98b6102ee1a242478457139a240c4bb8445032257221bdc33f14162be4192435b803a0c92198c33106a30c8c192434f909e000a198c331064a0cfcaf98a0a867f292c0df8a9486632c1c54a84dd16c20cc456c8b63245a2d1c59b8325152a007457c8b652c8e2d62198cb63064a16e454a801d066216ec591433191ea282c192801d2be605da16cc1b3152907261cd884505b2253430b81c8864b2d7c198955a8623009c38442ff8b3a5d5a16ac7310e660c9214fc79b00410a261fb866884ff181c21e844084b32c3c0e18a6c83fb010c0eb41eb8ade061c8ab40898112075a048c00310a602442e780e103ae1cd409640918006214ca374089aa8e1ab4354827f03b21d2a01dc51b06161812001c09103ae024412c803b08da000c3a5805f0aa6198c2b9802702ba3d343d081eb130e19fc2698ecf03fa085c26c808883d705645e0853d05fe12ca01dc00304b21d2c02f85530cc602442b98027053e07ac17f803b03ae05747a687a105124eb45e04289850615048d1889b117a45ca0f5c29f0cc6000c12c874b00be02440f5862f03ae5cec20282890b0e1cac27e811f0ab10a2630091471296226c8d2855883d70a7c00182590e96017c2a9866301220a0c2b980270df2040426c80b905aa194432d973b1e9a1a6c45f84050f42453c14481eb300e0fa41048446853f000c12c874b01221584af9811b0c5d09660488573004e0a7c1ad81d91ee61e040ac831104b2097c69543119c9a099439e429f8cc60c44048829e86230244013833e8007198c048802700060c4419fc32b0e721b5c368872303b20c4e114806c8623000c0488287053f0574036829b84520ba20adc31105cd000e33180910ae6009c37c856306ee0e1414d82870d361a9c14f83bd0006164436b8c2b0cfe0564378851b03d60c2c1bd40038c02451c4a4894b22b6226c0ad800323450a7e300838d2bfa4dd4451838312620abc8a3859085370e142b1860106ee1be41958739055e0ad41c1940906f1024601386f90536024414f86630e721b5c36887230e1e08a415782b500da1d2c00c87c1071a0e0c1d48378853f024414d8027053e198c0f4867f1bc10a7e10781592a8e4a942a9809105360654013866303ce07a439c80b91bc21b5c368862f0ef63ef43d0820303d60a7c12589a300da1d0214fc2830df2486c189806d053d024614d815d06a2009c7a680910aa6198c3d096e9041e137c1a7833f00d90d469d68090869f0a6c35692a50122154c26f80271e9a057414181950df2198c0f387a102b2080cb74833f053e57cc4d187410c5d0a7e14f83a50c6618a430584b10bfe50f219fc29924350c76af9862e81230a6c0ae86a709be0a0c0ca80270df20d3c19f8019071a173ca3787a90202092c070831d0122502c16a83790ee2164445d894505730ae41c1433f804e0cfa1a7c0270e960cfe036824b28dd0a6e2b9802700be083c88d833f0c3643bc876866300260a6c38486a90d2e3c3c1a787530e962a6c54b962506a213dc12f841b1cfe32ac9a98e7a86a32f0c69a8bc5076a2a5491a936f0d9d0d3e2f3913f0b9e51bca6780e107320d445f7963c85371be40ec874b0c120df43e0916b05350cfe02f833f03b21d2c1af433f804e23942f043258c120df41fa838a862708a414c4311860e0c1476442e79e8e158c1848e5c8537179c2eb828684970e64114824b0f19065642381950efa56fc4238027003a15cc64a829b0e960564b12851a8537009c0ca8313003a5f4c0364195832a141c127c01d28dd06562a78847003a15cc013829b032a0564b12835b049d0a6e2b9801d108e153c0ac806d2c4a093e3a5851a832b0574b0f819484873d341c98f0e80671e6c019423989b208e45b58243238508e60eb84350471090e0eb896f03f208e621d87d3271e05a20fcca9703862daa0b4c1f9067e00a2016c009005a0a1c17481d70fce08e2052c9c10f5900b60049095223600b487c8043086a02942d2832505061e44010821104060d3c515825f19ce05a481840a5801245bc3c8835e805b179c38787e717f25c24ae54009801200b4052874b153a2cac1ae8b4f240e1aec5704009814a002417340338d7e1e543298cad0c6900b601990488013))))) (q (q (q (ReplayFast.packedGroup 6 0x1e60d98ad2806702ac019802904c601e405982d9049204643a5835f024a552c11c873705121892092c119006601e401481890d160494948802d031a2e1c01980290d1604645508401095906362d285e2824b00cc01480ab03121a3408c82490166136c542812901c6470a08cc24900f200cc055852509b200a405fc323293902ce05581310156135c0c480ab097e135c03c803303ae1c3c01482110406088c103867d050608f4588833480f30a5c019c07905d20924059949101660b6403c80330516047c05f83f7023102ce0948079049202ac26b82e90c36132c26a917b233e0fb4019828b0202062413c83db024a51bc03080e10401025e070817b034a09ec13640338492025c39980ab09961af405980270065025e1248733012e0c8c14f409784921ccc03c82e90c3600f43dd80ab004e1af48988d0723622fe422984cf097219cc8be802110aa1e243cc97a1115204a404b81a5238a03fcaea818c849304c40554119888209241d540bf8c4a092430140b38b3e1fb401040798156046403c81d1025644ec88d821680f302cc08c80ab00f202fc16484510896132c16c829122de0b541bd94c128dd0dee30d8677047e0cd6009869085ab13a42f783f70cb90a4605580b300f202fc16484cb02320a4442a80d728dd0a462298290859302ac059807902321af49e987ed05230cbc99b8216817f133c42786bc80f302cc08c86770156040401085b909aa133c16c8e910d7a4f4c30c8617050e1b0408f894d0e3601e2059c11901560a4416484d70166136416c874b050e458405f42c9825642fc39f4291823202ac39a81d10256019489d83e8823302ac09880ab0c1e19dc3998e91099e0a7a057c0c306ed02ae31780ab02420a4431740ab82320f6c2208263059e02ac0578029152e2a7c059c4510e661cd4264954701660b6213fc7b10bc5088e1bf85cd0e26171208fc3db05aa127a08bc11f0e6a00a439781d7022e088c317827f02420a4608a83dc84ff18bc1ed811b0881088e37c810109a2135c8b082d906f60df414883db0882181c13f803904450a460298291093e105c2fe4291852225ac43b4117823e1cd40eb80290e5e0cd408b82d904c60fdc16484d104724584312426387b6098c22042c98c5e1cd4014833507ee048414b85fc822f00a419a85fb0df20fb426b862f052e045c31386451292252c3e5893311e20fac89a82c90e9257fc2fe43eb87b6181c220895d0b95045e1f58479022e19e208fc131023d0fa65419161042d0ede3698582824b127c23c83b70b9a5d141ee411f8c5e046608f812508c204641ee4125824a045c221411f87b6101c08f8440879f075c30b83028793396c31743c783ae543417443bd8e6a21521d2d7a110a904a609483a487534cdc15683a5822218ba1c1c62726d50b561fb85fc817f0b5405f437f8e021bec24f437d8b9617541fb85c486f70fac2fb83f70c9d074620e81d105b10d1e26b82d8867f15442e44339aa0e3e72198c30715f909be172826e865f0ba4369816701090c0e0eb94ff05d101fe03f82d885e708a4387424387be0b62119d10702d608ccb17420b8aa20b620c9c195031325ec00e82a881e328542518b6c8113083c1744065aa8e01942bd85750b020a5c88d82e903d651ba032d11b052e1aa404482430f7215cc417884703261dcc0329277227d0196044882f2a8e0a5c30c86990d52009c12187b90ae6211c0c987730f3a3c3c398816708a21b4c3948455041632441a3806505e604e40c4821f01e2085c163967124f10bce1218193272a1dca044d11b01110a5e88d81d684871b4c0eb816712b505be2aa9654817313ac129915e81671d2c3c9402385e6057438781d7109a0a5c2f0876f08e21b6c01381590eda065400185730ace198c28981e7048602e41c987230c6e02542bc853b2486008c88b822f0d3a39441d340238e1e1bd419c83a30036008c0b7962501663a9216fc4d70cc2155401387092a761aa434b86a31f7a0f84a49429782ba54ea059c1f901660b62139d29727fd07560ea89c4814300ac674822f014109a655181c3171109765b581f92385093620a969b0df6225a11dc41d05b1086e1cb86348433124c985417d92360b620b2c2dd0bd5035e00e80d6827f139c0b192552439035e0ca80bc817f1e4c39a81d0817b03a409f82592fba300c1cf80d7017a0c7c9b480bf052a01b417782df0a5902fe09f82592fba02f418f84db09c60e7c9b4877d004e0a54308975d05de20b43c8980f017e439c0ac81c6827f08ec3428611052a086409f828302fa002405e831f01d209ec16f81650f36086c37d8713067e17320b2c0212556083c0b2423b852a086414180d7001210040be80bd05b20c7c12880e904f6152416f823b153a12acad0423b8f4e166447090f684370a0c24f83c70c6615041478297103a57e47c6421981ae02f40a5c31f00d904fe09f80e30b9d04fe0608283017a035c00484010f4e05f418f82d918060714209890f121a47c4457893527ce2a741bf859902fe1f5c342831f0e1e086413d832e81af21043af8195003a00243d880bd063e16d409f817d24d2035c12c82cd029607e4286823b0435052e5d1800905b210d436d84e5216602ce1e783b5016504fe3d88195003a002405e831f004e1df495592690d86096412e813f0dbe1b941cb87230296) (ReplayFast.packedGroup 6 0x43c019402d805a075c174867703620444748860f00ce0a5c1974111805a0ba401e862f046e04441334237805a075c11b82458896059c01e94c10646218211bc02d03ae1abc174803d0c5e019c19780070132099c85f823703620a8c4bd402d805a213c01e85ce839700f4430402d839606c4033802d27a617742f880130f5d00b60e58323036200f43178067001200b436c8635013217c20e5c2610bcd044604c811083630c8c011417599a20fcc1fc8cce814b3f3c7e483f519a5025e20e82d9012e02941248cdc814b0fcc1fc8cda812f107404b82d8812b029404a85c11b190296312855f04b617f204bd02119be0fd480b408584be00ca01ec323007a1c3c122806728de16dc04280970b06440c01a9040812f009c04e81870306451428c4085a8de00f438782910f6e451402ec20f025100f61488323007a017435484cb017a51ba02ec03d0646072c148861b00ce017426b82531d224f4c3da86750f76160ca378087030e00cc09481b1034a025c0e1955704d9017601e8323039651bc148861b004e16dc02e87351d224f4c26d867501c63d0202ec00900ce029404285e6807b0c8c00481cb0522009c0338131025a05d402180870f76179c01e946f0fba038c06a8cd901ae069402e8fde83970c8ca3782910c36009c03385b701c248b40968129040a084c02197df0936017429785370a72467c31f81cb05850a4603381670da6075c174808505220c8c23d97be852f0ea410b429180ce455c3ee828704c30c8c004425da18a0fdc85940bd817a01720d6c5b726e206b42b6852f2fdd0666b12829e81e318bc24b84a3095e03c4b5c8b6683170f7c8918b151479051e24e84a916cd019e0c585a500ce051c2d192a503320974164826104d7021c16c42618b4a167c03383ed00ea05a212ec489083a09720ccc18b0b4616940a392a500ce084c0cc825d85b200cc12e83f504bf0d5c17082e284bb09841ac826b203106660a382130b46169495280670912461a0c5c1470fda16942cf80090bce008c9e94147828e075a0b4c0230551051e2cf80090fda0a1a03ac2d92afa12845b5406780ce075c2d185a5028e019c1ac81690b3e00241af818b04ba1fa40fe821309ee0624093870f254a073c3bc81990fa601d41488b69052e4ecc3b14199833200a212ec1470b3e0024033835f0fd2168c019825f04d6066681a81992aea3fc417e819714fd066612f826b206a3a040cc830914fd019e2cf87ed04ba019c10782df80120a1a12ec7ed0b3e00242d185a5254a0a1a033c7ed0b3e002414381470066097c3f681690b3e00242d2901f00ce14842f34067828e00cc12f87ed02d2167c00485a50bce339c81893d307ee0b6426b806682d3051c2cf800902d21fb41c5825f2051051e16482df0b4616940c5818902d2167c004858504ba0b9c54d8a97153a051ca4b82d9126e12fc482850515310b9e16f85a50b3e062c0c4825d00520d9c568425d8d1a0972130cd8d1b8e098431242df8592167c00485a30b4a1fb46eb85e7050e148495293d31bbe373426b82d907ee083c64f42c98b3e173a0c5c59f0045051e2cf800924ce26f40a387570b3e00242d185a503161fb40eb92a50ec5062e14392a5173503ae5508a0305ce0b245c782df17160bdc5b782fb16f2062c075862f134e2d0a075c2df17160b245c782fb16f21b1455082f716de123c0c582830de603ac26a85d3032e374a17dc0eb05be0bdc17d8335067e0c6c880433f8dc60ad41ad4335ae5203aa17dc0eb09760bec95f831b8ad6532a17dc2c905be03ac25d82f705f60b94bb142fb8cce03aa17bc91b01d72a8417b8b7901d6518c21842f785b20b7c5c582e705922e3c0c582fb0c5e0bdc23742fb85be2e2c164818b171e0b9c57c8b6f236a0bde489898d23822d0a16fc2c9171e2a84b5c885305bd0b9e550882f00120b240bb8b8f2d720b7e5bc82df00062c4a16fd54716de57cc317849126aa243c4828915267e4eb4b9342c995420074501418b8b722a8458983fb031618bc0da8ae5165e003414e85b906ca08a40c3839926d20d320c5cb4314ae2e3c550818b245a55ca0c5c3fb16a6062c0bf88db101a262416c891b2a822dbc5ec8b8084f311bc16c4265803a002211ec4bb05b108b60ec803282bb197c318855d0602142a0adc22d05d1044e6a88d1b157a350204ac25f04ca3bda01dc00905ce056c01d402380460254426800906bd0256426800300120574143842d0bcd002604a8009022620bc013827900461c3c0eb80030f5e198c0098393047909e634b86a31e1e56fc00481130b9e009c384882f004609e43a587f30ae6000c1b3832f05be2a6c54b92a5085a0b641da85f4812b002408980950d5205742aa82d90a9e173c3a5882f0ae6065400183672c4a2a8c5368a9b152e5afc1648a98812b0254089410d860a0bec7788cbb021a37f2164d60b28dd06de080886081cf19dc1208acf0d4e039a089c009032a044c3a580090ae62e1c1b58a70822706dc08981c314e106de0db8a70853f290cac18a7e852f394418d81a685232b6cab08b6a8517343c1fa90b485130194bd642798d5201942688b0d0f65098e81683f72035088e1118028849340541fb902084730cfc16c42078cce0b620f1d33f05b1063642785e0824b078c27f411990aa0082059c41f05b102ae14a82f7038d)) (q (ReplayFast.packedGroup 6 0xb442840a989224d52043c26500eb013405480fb0c5e1dac03a80a9010e554406b40878152013404380f501f757cc0c440a9810e01d4026819304d1021e026880712f602a4043802301d502a6054804d100e25ecb5c80d9149d02a6026880712f601d40548a4704a2551c52689a7063902a6026880712f601d40e180a9167e03660df831c81531b2c026880712f61ddc1c88813131a244c04380eb0046477c90882790c5d021e03a804d100e25ec3e28807038616ec2b94075809a0a0ca37801d0aa625ec42995472d724eb490d859f01d601d40d98ad515ce036456d8add15be04943bb87a52dba4b2c2738543110a0b642c7862e80eb51bc2a9804d003a25ec429921b0b3e03ac9d696b92a8e291c51d8a59149a293c528838f02f21e94bf6404d80ea00740548111010e013407d8adf14762b9c273854302c616b43bb91c11312262c325851f243a0f5c09f88d5037e051e57c862e827f2624325921d0766154c0df8667302e18ba07dc04d010e01d400e812505060e9c088813f05b206cc52c91c1131e0c9c0d080fb0182032c2b59101149d04fe0438075015204440d98553003a294452c81ff234e0c8c52684f901d502a6088808700ea01342cd80a905b2007409f81b314b247044c6891303fe5d5cbd285d0827f00742dc86f9135a0f1408180ea82570dac1c340a98152246c03a40a9810e01d4095859b022244a431781b5224a2b6c075854b0b361be431780a924ba12a456e84bb1ba2557c9fb8e4f0d6d03ee37c94cb01f504ae03a859b010e013437c828323b20e9c092953101f744a425b86f301f6510471c412587220e3c5734111822201d2043c075010e044600e8068810f01d404380bd864603aa043c0870c5e06fc03a87c50b7200742dd8a42810f01d400e8075010e44a42cf80eb268620bcaa08af928c616e402685bb164e03ac2dd981b043a1ddc8e08989115e2c943d28689259a065c138408780ea2be4a3185b9009a0b6406b8069064603ac043821d07224f6c3d2880d1499021e03480750b7203ac2dd8b2680eb0024026946f022209a48e0898d12ca262432583910d8e1ddc04380bd03f201d40af81f905b2070c00482950f0600341b580eb0f6e1f445be93f30a121da48e440bda8de044402682690eee0e4400491c11312021c4578283017a18bc0e1842e817b0b6413481c300121be405e8a53024a03ac3d28981101a071426080e3085212e40fa4125805a1ad40eb40878c96241413481c30b9e021c529812503f20efc2659075089104965748b75010e199c00486f9086a165c247929d084e0f5cb8683b3087e1a14494803d03ad04462e781250ebe03aca3781c3050604445ba80d700121be41df81f90a2a2d3c1ce8324824b51bc0e18a5302222dd436480d716fa049424484cb03f2021c333812b2e1a0f5c905890f0c96545c3ab892d02b2210432b412b884e164c1d992a5243a2474484843f0d0a075a092c283009a51bc0e1811116ea1b240958a5316fa05342a185ab01ae021c333968d230e0c3c29b83d708460ecc90e813f122e2364486812502b205140a382dd062a541c8ed80c1169e537419681f901e203aa0a3c6f91cca39a473187112e6e399a092c0d7010e075448f81248257070c5298b7d02222dd406b855503aa004c00a80832d1a0f5c333918707860ecc0fc86e7243a5454905411195d2035a079c02d0b4a1ad413f40f1805a1432026c04d01e20c8c07440f1809a070c07480eb0df200740bb85bb1639028626382d8809b2b540d98a46807b02bc01681cf0096188405c92a522c24f3c10882030ede14243bf80a119fa254c07883e10c7e00f4a138128807b080c108876f0a1233f418881cf078a1534026803d043d03c60168cad01e501361f6802d0a6614c42d994690d9a59ec2708c23177a01346228c3302020a14112911e81434a940258621279e08443b78311039e0f14284875f22c202bc01686e909be03c42db85330a6215c42ba85b304ea59ec39684e1027a07ec4ea80a081e300b40258621279e4a943b786e90422073c3bf91610a9a02bc07883ff007a46b2061c0c32cc503ce5bb85e281e300b42a681cf0e864e5c16240cf825618ba066c4b712f5030e090811b193502be057820f005a10da057d6b30806011401686b1279e4b9c3b7854d21ca009c01686b10d3e021c0b08b1720e100f658b957e805b00f4066802c80cf18f406189e5015d00f6016803d0012019c107828680cf03c40678677047e0274820802d00ce1f740d18167076d00f607880cf005a019c2d8803d0fba455c1078166807b019c01e802d019e03c433b823f2436154416940f185d2083c01640cf805a083c3db8111004e00f4317806705d20cbc3608677035a050c07880cf039203cc74886190c2e0254a5d83f305b222940a3897a81e7019c1978027019e07240d680f1028600f40be862e819f06b4033832f028603c40e580f302221b040b386d30f6e0ba40f5895b012a0fcc16c8555019e1062079c03d13561a1c079818a81e306b40a182e900ce0cbc11a86d302ce1edc01e86a901e2072c0f58399090a1922078d21101e106b6033832f035a1cd41a782de835b0ba4033832f007a09140d884e103960e6407981ac83631edc03382e90cee09147488617109e18d2078c0f105b105f64bd84af02f9044610a802c821f) (q (ReplayFast.packedGroup 6 0x2a425e826b05ed02a60ea802d03ba05240e44079800209140ac4069909e08da000c0a9001a02dc3b6800112a61dbc078806914fe01e40ea81e304b619540ac9701056e0e8c159807081531e4405b4069816e00b430f81e700d206b43b780a880d301a411b884f097901a601681e7016e187c06280690a120722062c0b7017f140c0ac40b7801a07542f0882f03ea03cc8f240a983921e4411b407983aa1c3a034c0a10979000600081e30b4a0322000c7910001017e1a086aa8003009c00081f505e1013634a84991d7a0c1479d400d861e01340a6817f00f2031400695470b72044403680fb06ba16b43d58b2909ce164c521805f122e249c2128069037e09b2034c2250019017e03c804d029a03142dc800d2a8e04441ae8b2900da0754a8b875703190136062800d016e01a4062800d2a8e017c2dc804d0f8a0c5c1878251160202a45214069818a0074062800d2a8e16e4088806905460dac05b4069818a003403480b781d6213c0f14069818a16e4006954702220dac0c480691486040c062800d2a8e062403c85b902220dac5948a4300d21f1410e85530a86139c3d2805f028e604c3c6839905c60b843df97e1093a0304532891712c2545c90e87cd07661c843208b1d101a221405083d7038501e6062800d2a8e16e403c80eb062e00741288a43037e051a054c311020501e606280270469003606280a9004e08d405480eb00f202dc0068189062e03142dc801d05c6094443f8b30801b03ac06280a90b36152c2b9836b001a486a05bcb2501d60b2417380c480f302dc06296b900be03d403682290e1e0314b5c80a9017e03d40368a430b36152c2d8980b030e01e205fc0b7018a0b9c07540b7818a5ae418b80eb02560a8a054c0c5017e062417d87c5062e089c5948b2509ce0c6c1878b3101522c9c2a98a43063a08f405b80c50b720b14081c1b302050c7611380bf03120bec3e28317164a0c6c1878b2909ce2cc40548b270d12290c3368159009a2c0406281bf09420ed48a9826501ca3acc7558425090618649fb431b8f8a03d618b80f4844f02fc17d87c5062e04ac06240f5870e0312006c0c50b7220bc425800c817f031418e80c5000603d202fc0c5044e017c05f4227805a089c0629547070e0c5e03180c485f70bec0754315ad720622162c5c30ad6038c24085372fe902fe11380c5017e0b120a3c147018907ae0a681eb01d50c461cc875c861f007406242fb864603120e0c229029903d602681bf147d031606281c1037e06cc57082d301c204a40df81b315c20b4c070808103662b8407a82d3138a2efcbef876681eb06cc57082d303d6053407a81b315c249a416942f7835a04c2113c02d044d0b8e52781b315ba06fc00e8b7b05ee062417180e106462efc59d8b79029a591c0a38b6685ef0bdc18e8b75062e1f2217bc1bf149d0b9e00e85b906d6000c08842e3809a2c2a0b1c16303890b8659886c5164d0546279815085bf186c11f84de85bb1cac30d8451007a4fda16cc4510cc901c6038873903110b4e587804d15390b2654b804d16110aa61b68a9c854729fc0268b00853f04c413580810cc90a26398954705bd048e091813084cf04f4bb8424d84ce062211cc6ff0e7606220afc94305121ab20a7c20b0142170a0a6c14d169e0a8c524414d829a00745aa8a4902be2d341548b1f029e08e457b80d904da09945a4824d169508e6075836900da53a20afc2a9003a05344db823501d60a7c5aa414d85520624b5c8b4b2a8e2d245248261151e0b245a6814d10a6057c11c42c98312098417242c583b600a2154ca49037e2a3a001c85300050a8e0e08a8e853f0b94132826d169621fc5a4429584d20f24067429184ea0622140c0e3067109fe060812884f7090c240410182025aa213cc1012d4903de08080f681f3040407c4131826218ba096c12d0c5d06b60d6862e834306843174083810618ba13ac3470c5d09ae135862e80fb01f4317427189a218ba136c4cf0c5d09a625c862e84cf13143174265898618ba130c4d90c5d049e093862e8103020431740e581ca18ba070c0e10c5d01ee03d862e81b7036c31740dd81ba18ba06fc0df0c5d038e071862e81ab035431740e783a6039a110c1d304410616016818482071f1408141098212118212fc0090ee5097613d838883ef041c0fb425b804e0cca12ac5890919094e0e985e884a31f142dd42498dba1e12122c1d50dc100060168000847f00b41b04237805a1b520eec02d03b908d638483c4845b00b4287422583aa591210fc02d1a0d07fe0168aec83f700b435c41f9805a08b20ecc02d03b107d60168b2083d700b488241e3805a44620edc02d0d79075601686b483970fb41e641c987da0f4a0e2c42105b1070e20c82d8836b102416c41b188160b620d6c4cb05b1068625f82d88107020c16c419788060b620c8c3ff05b1062e32982d882fb103c16c407d80fa0b620bcc54d05b1059e1f182d882c70f8416c41618aaa0b620afc48b04a904fe1338280824b0974686411183b625ea07dcb3106ba2d5207ac1c3052a0d7432c40d985b2135431740a98d12123c21385970f4a115c4e681912da5021e06b80a923c6286a03ac4d305b101360268075010e25ec07a80d9001103d603a8009009a021c4bd96b92a8e20bc5238a59149a293c06b96cd03c5035e3d187a501d6) (ReplayFast.packedGroup 6 0x4d20aec3452b2501f60ae8161030e00f40a1826b040e085c0b1807d0401061e103826b047505f6071946e82f3000442a41678c5a5cda07bcb112f8a18b40de973701ee116a0aec26b03f1056e0a780912049053e1658110814b00cc04b824701490516bef946e82870bfc096812f81c251ba08bc5690aee1162086c60f051208fc17440f98172116a07bc03d065503c624a84ab16e903b619e903080cf019c1168286812b050c04a83f30d81037e87891c5019d0326117814c80fb01f40b380f0815b0f9c06f848080eb43c4080403b94c61cfc0c44007802200ec0038fad015a01d43cd8eec81630a8c17781c680eb004401d80ad00ea1e5405880490192072c10340c9802200f406482a2816307241034075815a1e5403a8011000e0b047d682c7015a085405880ed235e045a076c04905ca03b40978b04816300f403a8007221602c48d7820c816304f4151823502b902b603a8007058208ac1638fad002200ec01e815b0472085c022805701621ab4973866502f2065c1358f0f015a3eec07b96b9036d02c603a80072216004401e8217007602c4057830280ff42b4809870d2149001e07c8075000e0e64008803b007a056c022807f09d60434332802705d205e40cb822b1e1e3eea086c2150163004411c86ad03aa02c40c4407f808a16dc008803b007a056c17484110392238c0e9822b047202b40be819700fe115422681d51ca200ac0c182cc81f3004401d80f9000e011420881c911c608e41358455029e06da003c011007a0ba4158800681f300440f740b180da03ca03ac03d00220ba41568209000f001c0674059995202c201dc6190c2608e2008c0b9007a004401d80a100ea0164191803a81cf063c0a6409182221b240ee403b897a00ea02fc3a905d100ee00881a104ea06d40d8803d042e00ec02f832b081a1e44038405f802206c401e81a1036a085c0d6803b233a09d402f812900c20ba458283a901320c64073951080bf187400480130a4e0ba40eb8129079e0ea420683192a2219dc3c8851d0fc21fcc1108187019a31fc2c1403b802206c401e81b5042e09d40d081ad05460ba40eb8129269e0ea430c912d0a3a0c6403083030f6e061c10096870bca4c8402f81c6804703346264011802200f4174401181f2004401e810d00461874332801522e20512011c011032a008c04880f9007a17e41a0834b0a8a0a8c01d83bd03ad065601e875101f200f40eb8619060614240e5414584be0a8a073c25306820512048c091007a039c02281950afe0a5ca8881d6832b039c0228091002200f43a881d7025209e4a2880e52a21024601e80130122075a086c03d0ea103e602480e7812202e601e81d68123186416c4011864600f405c81892a8e5ae4130809103ae1a9c39986650022004c02282e9042e1d0415680f88123024405c818904c25ae4aa385b1007a075c353872b0cca072c0088013008a0124275859b01f2149c17487352a221b640738349068a07340868147056e095c4058df2812302e40c4803d0121064602b80f883170444bdd81dc82df00741b440b98df200f43a883030c32075a02cc619060500f61d98621009600f405c816f0912062c33281c908a209b425a9547031206440e7814903ba152403783d907fa23ec48697bb0372044408187270e1e06540808f0f00b106567078740832301b40a481dd0a9201bc1ec83fd11f62434bdd82f30221062e0b780b9007a028403a823d254a00740c480eb028e063443f81dc82df09bc05c41638316058a0b6cce90cf503ce079816d0e3a1c342e240b9841e02e408bc4bd026102e6025862102de12241078255001200f407581cf040608443c8878b28de02e40ca811700da092c0a481bf0366051c08885470b161e941c893148173095401e804b10aa02e403686f7073a094a05cc03d04aa215430885b70096188405c81cf097a09648e280d501c239447dd802b23b606440c1866508ea069a12cc18904aa12f401e885501d6012c12c82230052207434490f302aa09fc0d6818c84ff012c31086652212072212cc4df05ba1bf4bec825884ab083c25e8255001200f4075813108a206b413882690e1e0624010806d045206fc0ee81110b161b2413f821884ab12f401e80eb009618841d98665053e00242448275034206240a481bf031a07742a393e50d1252b412a42f1870a1c4c1bb42cd8a76160c1a2881f05990486b3081210236327201ec00100790a6614c814c85cf1c2c0a641a78e1e069c4d2844f0b4204c4208823885c71c2ca374225860e0892052c0a504750b8603a818882eb00e410e40a582ea0292166c74f0f850b2625883f70c1500360069476858b0034a3c419b801a066a0d5c00d03550af600682bc84af003412b42a3801a29fa12dc00d08b9031e00680c684a300341ca4245801a156a11bc00d14f508d60069700844f00341ba4225801a4c5a10ec00d07a9054e006815283eb00341b741e3801a0dca05ac00d016902ee00680ba83bb003454c41bf801a2a720d9c00d150d06360068a9682ff003454d4149801a28ca0a3c00d154504ae0068a74822300345364103801a297a07dc61903f503d67f68321201103ce0b684a70e0e174a078c161038903263cd879f2de200ea062c0eb03b20cea05bc161038502a600682cd14d90006000807995ee01e428480b70eda)))) (q (q (ReplayFast.packedGroup 6 0x7c4013805d0252079c9df8467075a0af200bd547002612d40008015848a030a009d4b9003e004c00a84f12ee2083c0114015804a1a8400080a1002e3c3c2df85b100ea005402080430047019c3c880b08027551c00f80250d42000405080171e1e0624054844b096a004c00e81f10045004eaa38189000202a42df84b5014216742d880750026010c0c8813f05d20d149b880c71c2a0074128401f804a004403480a10002016400b859d004a004422f842b0aee551c25a85b100c6007c2df8f0f03fa01d202cc21303ad007e0c4801f00b20bc4014401f831202a400e80cd0de640ea00bc01f002e0402033c02505350196381936680bf328c70b83f71c3501161fb8c9e804b00940168063000207e40ec81a305460ba414386770e6a07ec0ff81890e3e0b3c236830b21ce056429e402583ae083c01680eb004a0004087808500be551c0c482cf0089018e004954700c5017e23d81b6808b1a2c08a8d92804b0094019c4bd0001009601684890002551c05084b5031205bc00e8189005a03ac06687db12c224340c5400180020114012803280bb017c10b4025804a09b4013805d025e04a202ec081028900ce0228033004a09c40c4826d00122154013805d02320ddc1c2838d024e0204383837928de16440ce83ad03ee0ae202ec045004a09b401a806c80b30c4c387404581d60094138826d001209a40d680450de6033442a903b03ba0b4c2c58147022208643d2829304e50116012826d008a0ba40eb805928de05ec8714059804a09b41388033008a0ba402e81d708a2019c22985b500ca544404580590c22564a02cc57d0bde0164335406583a616d43de822f00c9019e0948217225a51bc0f9818e80cb009403d808119d200ac278847480bb009413681ad04d209c40c480eb001207740df81110122162c10c80c10196040c2f6806c808b00cc012827104da09a430880450e1e083c094809900ba5f1437a946f073a1aaa02ec6110312088c03883a500da0d04171404580ba009413882df08a2184401981ad024e01142bd82d52b8a0d540364045804a049c2288611054616d4019826d035a11d4a3786f7034a0a7412e804480b318340d54045859218ca019c001008a00cc393802504d209c40758059242601940eb82e90c1e1e6c13b4065800203ac02c86c30c820094138818904da00240d6848900ca1c3c342872112d224ec9f381be80cb000407580590426011415a812880b301140198727004e0094008827104da016494881d70e1e185411480650f3613b2032c7c510aa01b403340598c820094138818904da002413481ad09121a1402c8065037d019e10a802080cb4f9c12284fa80b31e6c3078033008a009c393861109d90116012826904e2011434281890c8209b40048489035a0754075816700660b4c9f3893912ca1c8406685b503ba1b2449b88af004e1a8430780111e1e19546a584ef1f620164652878f08ea1d54bad83430256053456182a2808b08440eb40338c820094138818904d206b41368489006600b400480eb029e1a2c392896112d2243449d93e7161e2dd415483d90d9211a42ab888c80671904012826d04d209c40d68489008a084c019802d03120024075810f0d160aa49f3893912ca1c8436184650489011608681d6804b0bfc012807d28dd0096022802502f2019403c817700ce00f404a946e80cb0094022814308b6019435082ff00fe1bcc377817d061901fe022802505fe05e4044807902ee06240a1807d04a201fa044c2ff011201940128143074e02560228025028601f4379871501c60c3203ec045004a05e403c817700fa050c04a80e32b4902560c480cd01e24322044c45b00ca0114012807d02860b7c17f817901da084c098406588b6009403c804502ee01f407d82e90bce1f540c2859d02f1011603e814301ee019422d8045014a083c04a404581ee019422d95470012050caec82890bce084c0b14025804e00940af80f700ca116c3528699008a034c3948230808b009407b806508b6093c0a1839d0262438c0444025849e0bfc2da802702860094096813101b60354022802b1ca2061c278818323b6069c1e38455030a00f2012c02708b601f405682e901f61acc33b815b1952050c012801302d6020407c4025af5a009c22d80ad05d219dc03e80fb0d6632a40ad88270462045c12785b50f3a037c055870b004a14fc1768e5101f902aebd6802708b602b4174867700fa03ec3598ca902b6209c3c8975b0462093c0a18233027e0ec487993b32f8a02aa0adc07d08b602b417480fb049e050c1ce8759025902b60c4845b049e01f40a182df032a04b407182ff015a08b40ad40ad80f2093c09882ff0dee0624056881d00da084c07941958faa116c16f824f004e04c402181872b663ee20c3c05701aa4da401540f9804e03e435986a1195209243de92c1030e06543ea84df06a50656174879b0329061e3de802701f21acc3508ca9258209242da8455089a00f41748187032b085c206941324a5061eb9f81bd06921e3c95a40fb8cee0b7c10f80fb0129029606785290149058e29480ce81ef1ab407c40ad81f21acc3508079004e01f40a182e9007a5eb427680ed0c5a03dc10981e71e9210a405682950042058c03640ed807a00240c480ed02220b4c2558fd5024a0a141028f8a82b703c40ad416385da) (q (ReplayFast.packedGroup 6 0x357468e82ad01c6026418c80231b2a039c0bb81688003033403386770096190401b800d0006118404b8cdd019e015c30c9807000a042c44f88a10f8a034c4738873000e40940398033027e00041b8804900c9000e06680570116190406680670c0200340088019006e1a1402580050126023404791a500b6227c4508c49188e385c66d885f10fa21cc0178073017615240b883f102e6085c8a980e304c6000c06b8123203a1d943b087c70f9e1d142b2405b811a001432080cd00ce18040068011003219dc8d2889f11ce016c1fb805f042e0ea4071802319c6000c06b8ce5016f0c1c0fa405b819a019c33b81a1290a328c10b83a900860c640118ce30083039c0bc401987b6047c2fe866f03550036033800d0202035c02083230031010603380cd001a04043e280d7006e1804025805b011a089c033830505f202dc07a8e191cfa010405140f5824e38846f6800900825a8a05bc0b7024e384409e8dec816f042409e8e7c80b7033402bc6010355003630080cd009e012c00683a1024e1182006c04b019a19dc05780b7006e180402b8e1f060e0cc4006889f0116001400588e7001e37b40fa8041019a074c07e82830706382c02d82ab0056385409e83211c21015e01b80cd00ce074c0938099204e0c1c198800d11320014005888f00ad035e3f3810080af015c0078e7d008200ac09e8fed0e8e0bac07d80f4816f40540938e168097021c0788131016e012c066867700ce035c05785fd203e406c6c68ef7023a180401b8123058a079470b889f012a239c0fa41238bfa0c1c3c8901c81af03c4244812281a7019c347404b809603c405b80d701724062027c08d0355012e05b80f101ae12240b39019217e075c6c986210096013c08e800104d502de07880d7091202dc0698167217e387411b8d9281a717fc1f980d3016e03c406b8d92816f0fcc2ff80f1010e03340698d95019a03c403385ff07e6034c6a2803f07ba04c409780b70f8a1f9c6cb8307044d034e08e84390072034a097cd991e0600dc08e843901a70ee48aa80ba816f033432083b309120fcc03e812f0382034c12180b6825f01f41f983b30912190404a8183030a04bc03e812b003a05b20c3c0550705061609880f11b3208dc710412f8dd6090c097801483070254069807904f502be0578619021505f64ac81aa80cb019418283071d0e1f9c74240659e061f9c3ba400380ca000a095c12b0005046608c8002822f045c00140918122000a0b7c16f000500060008664821f000c000810e81e703cc00140c5818a000a0bdc001039505e625b8002815f000405740a98152000a080c003000204020bbc001033503e6001800101f103de00080f7000505b600180010dcd03b6001800101d9038e071800280ef000c000807681b7036c001416b84fa000a0b4c25b0005034e0698002819b000406680028197032c00141678652000a0b1c9cd000502c605880028043008400140ad815a000a052c0a50005057eade800281430284001415b98aa000a0a7d3df000502260018001011105369d38002814f0004053407d8006000403e414590d2000a03ac00100ea000a034c003000201a20a1c003000250c2033c0030002019a04dc0010135010e021800282831c1c001413f8e06000a09ac71b000504c638c8002821b1a24001410b800246e400141058e2e000a078c71d0005035e3888002810f1c14001406f894a000a036c4a9000501ae3908002802b0054001406380020632001c001000601ac0c9818d028e018c08681dd0366021c06b82e100da040c96888e880db0004031808705c201ac0c68193028e000c08681dd0366269c0888105029201bc03680c108d603c2082c00100c6021c170810d03ba06340c981470366000c46d898d1226258c0358105021607b4078c0f102fd04b63d587a503d5043618a808680c701ac03184bc810f12f40354003801200740008147031a002418a81dd00d6000c0888087036501ae000818d026a043418a82e5026204b40ee817f00d60304235826a826b04fc098812d018204d40be81dc826b00040df8009031a04d4135413f800206fc00481b3031a093414881dd15d604d449a80c112ae04fc0b480ea827f064c0a391ed11b625fc081806d022104d619b896281870004b9240338186033a000c0330b3a0004bab412f8416070a095c6f90a2d046637c8166822f1be416d411582da053206bc0d70311043e37c94508007000c0c44087810e0622086c2610311040637c83ce81fb0c7ca8840fb863e0f1a07cc6f9060503de37c835a81e35bfc0c440ed8df20d42071c6f903e500d601a814c80ef1be403b40df863e1a0206dc6f91621035609a814c81a71be4b9b40cd8df2076a065c6f91875031eb68814c81870c7c3ac40b18df20502010c6f9004102b637c915081570c7c51c40a58df2257a050c6f92e81025618f942681131be48bf4085868a053203fc31f05dd01f637c94b080f30c7c8a540758df216ba036cbbf029901a637c949e80cf1be49e9406395f6062202cc31f2259010e37c840c804b0c7c37a4023863e090200fc3550299005e1a0814c802b1be442a401387360532000c02500021acc0eb802503d2000600084bd0026005c00e84b52a8e009400a92130e4e1bca00ac0012a8e12d400a4017803a167492080132a8e12d40128001002e) (ReplayFast.packedGroup 6 0x32400386010002000c0278677014e028400c801b03c2226444d87cb117a2af40068bcb0082358a00dcdcb1aca24fc3494019819a019c06b80150016001c30080010006013c056881d003236e46e5800d05ea1a4a00cc601009e078444f889b11ce22f400680b71b7d005606680070c020004001804f028204d402585bd08860e34008862503c222643e58881157a19e402180ad08c62074315829301a1002e06680070c020004001804f028204d40258019001616f4221838d002218940f0889911361f2c45e8abd002a00343154019819a001c30080010006013c0a0813500ce012c08087e10fe6035c6eb8de917d22fac00880df1b9a0a0c157803f030e35c2005c019019a001c30080010006013c09a83070d260014005889911361f2c45e8abd001a35c40558dc08033033400386010002000c02781351bd6002c18282f91a7a369409e807e801703340018001000e180402582c503be226444d87cb117a2af4002800d001e00540058d62802b0acc08b881d004a028403c82650162005404e8bcb0fba1fb42c1400f9ace36ec40e80ac801b0a4c168400b855e009400d9252800b033430081df11321f2c55e82c5018205046b682090251000e00080070c02050409a80cd00ce19dc00580110006049c0028e491c7a34942c680d703c206ac723889f1136022c18388e7117a07d416882830045001600180cd00160004003808100f6049c0088601026a019c0e9800d019200ac099801907820de431195fd0356035c44c80050796223c0078523027a00cc1e840198c02033400c80d7005e444406681f4805f0c1417c83071bea04f47134019826a34a4afe889f11ce07d40f183070f8a0404725400d800603340058001000e049c3008135005e006469495fd0356226c04588bd001900be0058003024e001c30080cd078200dc0d5808b000a009414182af07060fba00cc06701ae02040938019060a0be41838df504ce389a00cc0cd00ce035c0ef889b117a00bc00c8d26801b0034168402f819a077c44d88bd0cee074c168822505061f1408580db01960994077946e803306ac168808b001b0a0c0124003801604a406680110002001c0a0813500ce190404c8019042e0ea402c800d00060df468c80d727e60a8c0ac8305060e3b12001c06101b20684169800301fd003603382170752018403e8200801700040038601028203340258641001a033c01795fd006e2284439800b02fa034c684400b80020504067804b0c82002c06990b0801700040038141019a033c01795fd113e221c30081ab001600dc02586410c32030c0bd804909e6034c0798eb5060a054a017c04b0c82034c6e9400d8002001c06680670cee012c0e980af00f609ac040800d014600e42218dc3005e078201cc1330002001c3008135019a019c02586412bfa06ac44c8005111e00bc1c580f30be6035c04a8643001e13f409e852d00670c04606402f913622f444f88e7019a019c168828300b207d40f1830505f20c1c3e2810120b204f475b400d8c0204d406686850bb2348c7218e3b2bfa06ac06b889f1142022c002800b0126390442f887d0056003c18380bb1be2454c09e87610e8e3892003c677000e02bc00080cd00ce012c0068d4f1e52082476a8033005e3812019c04b00ce00340008007026a3cdc0a08f3304123b5433b80af1e5203346a780391822304c15a809b012a00cc1468f230083032c04287ed0215003633b8007015e00040a080cd00ce049c0068f2d1c0e35540ba887b13fa2af41048ed8801b001c0938677015e000403380cd001a01047698e03051e460c55e4041801a01040038081024e074c0288381033e332408140518082001c0938001019a019c32080511a82307c08940518082000409a8067019a05d443d887d13fa230c55e918517fe3b6c6008ed10506045c40e847304ca00543ee87ed02b9010603380cd000e02040938001026a382468d8df9007200cc141828d1c0220742ef83a680670b4445f88bd13fa21e4a15800501690036003807b05ad001e0008141019a019c3208007001a004409d812900330aec10b400d80020504033804b0c820032003c0010282019c0258641000e003606780d31e65001e0008135019a019c320801101b20684003800d008600646508cbf190e32d4017c0391852087200cc1350c8254cc00c8e091a3637e40178b731c0500be141828d022e380200cd73510da21bc3e58879043a044a006c1411e5a330c7038d5500725cd4a93821c800f019c10b805d01c60c6416980590007039c0bb4001819a019c025864100023be40088ef7000632e41fb81a10252085c02e80e3063201640208efe80070334000806700963be40088ef70bfe049c001807b0102001c0668d4500223bdc01c81271bf6023405a887b13fa51bc1328323003a01f40958eff286a0824766400780ce03340e98cc9067214dc72880c9013e08ac1d7801d0012043c2438f02800703346a280111dee00e40938dfb011a02d443d88f3010603641dd800928de13cc781950702ae035c72684f51e01000606680010096363c0018c8b024e34740088d8d007e0f740f0889f11ce08246ae805507060a0c15294751b16001c00b8d8705f207d2003c3af103a3664004832302dd000e06680010096363c0088d8d00ce19dc1fb80d903425214004805300a2))) (q (ReplayFast.packedGroup 5 0x13341514001800e03ac0078063000203b433980cd007a019c0e7807501d6000ca5d81bf2292011c151800b19d6052486f80d50a8e056a005c0cd000200f4033800700ea03ac3ad800c80030004005800700ea005432682a30d2a0c0486f8540802b001c005800100ea0a8c34a830705fa437c785400f82fe1d6c1514001854600040a0800700ea03ac001875b001e186400a8016801b000c0064015801e186407580070eb6000c00a400f81d6001c3ad8001010e050403a8003021619dc0078017802e11b4006c14b02fe153c8a4800d1a05005e183830b060212cc86f853c801f001c03a80cd0022003c219830905fa395c86f8f08801f0c1c185830109fa437c29640018016001c00280eb00060ba407c861905461a143ad800f0912004c000806b12c225a4486893b0912018c0bf94bb037e4f9c9f281a10a22482c0ee400f8eb6003c00ac001002705fca5d84bc801f003c18380631aa23cc421c8f2a801f1a540e8864d04ce0c042a0400da1be0a62003c0070017183c10880f8800f000c00580071bba046c81740078016000c00382090241001e00682e900fa03340018007001e02a40e082b502960f2c0838646801f018c0369027014a169a003c2a3000e052c0e080a9022240e47b08f01054e0be480880171fe90036001820f0241002e03e80cd0d0a0014075800300ee018c2ca800b000203dc17485db0ce2080c0f3803102220b0c16080e501ba03840ee8103084e00340a5863b030100360098115036605940a3400b819a01d4001902f0546002c30d820f0406050c6888f8f15fe434a005c4991e76013417c90df20c1001e23f81410b8d000e3cb87870006033400287910f2a185c0a1803b0022001c075810b0ce619dc03a95cb2c1a01a4080820f001652a4a4c856f0042052c00f8063028e06fc921814f0a76077423b81288017040400180050f221e5430b8143000e01d4ae5960d0a02011cb078088800f05ac628400383ae00143ca8791041e000c07580c5054600f400390bb1d86345c86882031f2a58943138150800f043403140038af2083c3c8879500e2009c3c38797017e011c001960f02aa056409c8501026e0afc0599127021d000e04b8003047603c4082828a800b05bc0044003824a08ea000c0cd0096000409a8141000e1804001804f001607040028dd71bd200446e681e111321f2c55e8d71008618e40d0962d0089001600a8003000e0004066806701ae001400680110031003602580cd00ce00040038003002a035c0028601009e3754349889911361f2c45e8abd001a003a002c0cd0c02013c0a08de7060e001200cc0cd00ce035c00a800b0382) (q (ReplayFast.packedGroup 4 0x40df80090006001c031806f000a051c420875f0bc20a8c3ab96250541001e031802d0016077400681bf0012000c00281470d0a49a49568111012204640a2836302c209ac003400b800a051c00581bf0012003c9028000801f018c03781490a8e4ea449c8965000a051c3be86e50dbe1b0c013881d001e058400083970e461e84342864100d5003e031806f0292151c9d489370c9600140a380010ebe05fc0cc8c66801700140058146801b000c00281470a6a0034007847d0c2200140a38825000200144208146801f000c0068005028e14dc1f28027035e06a42b7858100161b7c40e821b00010036031800d07ae06fc03781dd001e109c928400d80c606fc004800c801f018c0ee83d70a6e06fc0378009000a051c0d7839f0122482c006c90d126a05342a3814880174ab40004003800651ba002c0050291001e0e2801101650016000832328de018c0018009037e01bc2a393a9126a255c0038111025a00140b181dc800f06fc0af80e8800b002406388db01d1000e05e87c50003000c00080c50171000e005800702fe00340318003297606fc00080eb021a00a401380052292052467592770296011c01581bb027204f4081803505ce0a040bb400d8006001c009400b8002075a003c00101d6018c086800309e6003c27981590292) (ReplayFast.packedGroup 0 0x28147003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37633 : (runProg 6 (evenMask 217) (s37633,get4 s37633 0) p37633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h88 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3208,(R Z7656 u88 88),(R u1 Z3 1)⟩,⟨(R Z988 u91 91),(R (R (R Z4828 u32 32) u90 90) u96 96),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1866,Z6296,Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z7074,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3382,Z7782,(R u84 Z179 84)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5120 u78 78) u90 90),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2044,Z6708,Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z7234 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z3656,Z353,Z353⟩,⟨Z1316,(R (R (R Z5511 u32 32) u90 90) u96 96),Z1316,Z1316⟩,⟨Z2200,Z6859,Z2200,Z2200⟩,⟨Z2844,(R Z7432 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z634 45),Z3878,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R (R Z5777 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6968 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),Z7547,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3252,(R Z7673 u88 88),(R u65 Z27 65)⟩,⟨Z1057,Z4872,Z1057,Z1057⟩,⟨Z1888,Z6366,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z7117 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3495,Z7799,(R Z244 u70 70)⟩,⟨Z1163,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨Z2061,Z6733,Z2061,Z2061⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z370 16),Z3715,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1467,(R Z5603 u90 90),Z1467,Z1467⟩,⟨(R u107 Z2226 107),(R Z6892 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2861,Z7460,Z2861,Z2861⟩⟩,⟨⟨Z750,(R (R (R Z4081 u32 32) u76 76) u96 96),Z750,Z750⟩,⟨(R (R Z1619 u91 91) u96 96),Z5819,(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u109 Z2360 109),(R Z6988 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3099 124),(R Z7572 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3291 124),Z7698,(R u65 Z63 65)⟩,⟨Z1094,(R Z4977 u76 76),Z1094,Z1094⟩,⟨Z1965,(R Z6458 u88 88),Z1965,Z1965⟩,⟨Z2628,Z7161,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3548,Z7834,Z300⟩,⟨(R Z1196 u88 88),(R Z5182 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6787,Z2083,Z2083⟩,⟨Z2786,Z7288,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R (R (R Z5668 u32 32) u91 91) u96 96),Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R Z6932 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2892 u88 88),Z7484,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4568 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1769,Z6008,Z1769,Z1769⟩,⟨Z2482,(R Z7015 u70 70),Z2482,Z2482⟩,⟨(R u109 Z3151 109),Z7603,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,Z7725,(R u65 Z126 65)⟩,⟨Z1110,(R Z5066 u78 78),Z1110,Z1110⟩,⟨(R Z1995 u70 70),Z6582,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u124 Z2671 124),Z7206,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨Z1257,(R (R Z5272 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2099,(R Z6825 u88 88),Z2099,Z2099⟩,⟨Z2828,Z7414,Z2828,Z2828⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨Z1527,(R (R Z5757 u32 32) u96 96),Z1527,Z1527⟩,⟨(R u45 Z2310 45),(R Z6950 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2970 u60 60),(R Z7510 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4754 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1818 107),(R Z6076 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R Z7031 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3189,Z7628,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3216,(R Z7661 u88 88),(R u1 Z11 1)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z4849 u32 32) u96 96),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1875,Z6308,Z1875,Z1875⟩,⟨(R u49 Z2530 49),Z7081,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3433,Z7786,(R Z189 u76 76)⟩,⟨Z1151,(R (R Z5131 u78 78) u91 91),Z1151,Z1151⟩,⟨Z2049,(R Z6718 u70 70),Z2049,Z2049⟩,⟨Z2748,Z7239,Z2748,Z2748⟩⟩,⟨⟨Z357,Z3675,Z357,Z357⟩,⟨Z1326,(R (R Z5543 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨Z2848,Z7438,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z663 109),Z3882,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1586,(R (R Z5782 u32 32) u96 96),Z1586,Z1586⟩,⟨(R u45 Z2331 45),(R (R Z6973 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3083 124),Z7555,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,(R Z7677 u88 88),(R u65 Z32 65)⟩,⟨Z1070,Z4881,Z1070,Z1070⟩,⟨(R u109 Z1918 109),(R Z6402 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),Z7137,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z257,Z3501,Z7813,Z257⟩,⟨Z1167,(R Z5159 u78 78),Z1167,Z1167⟩,⟨Z2065,Z6747,Z2065,Z2065⟩,⟨Z2774,Z7271,Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3722,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1487,(R (R (R Z5611 u32 32) u90 90) u96 96),Z1487,Z1487⟩,⟨(R u107 Z2230 107),(R Z6900 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2868,Z7468,Z2868,Z2868⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1624 u91 91),Z5843,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7001 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R Z7576 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3296 124),Z7703,(R u65 Z70 65)⟩,⟨Z1098,(R (R (R Z5002 u32 32) u76 76) u96 96),Z1098,Z1098⟩,⟨Z1970,(R Z6467 u88 88),Z1970,Z1970⟩,⟨(R (R Z2653 u20 20) u60 60),Z7171,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z310,Z3563,Z7841,Z310⟩,⟨Z1204,(R Z5188 u78 78),Z1204,Z1204⟩,⟨Z2087,Z6800,Z2087,Z2087⟩,⟨Z2797,Z7292,Z2797,Z2797⟩⟩,⟨⟨Z460,Z3793,Z460,Z460⟩,⟨Z1509,(R (R Z5709 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R Z6937 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2921 113),(R Z7489 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4572 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R Z6044 u70 70),Z1774,Z1774⟩,⟨(R Z2486 u80 80),(R Z7019 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3169,Z7613,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z139,Z3337,Z7732,Z139⟩,⟨Z1114,(R Z5095 u78 78),Z1114,Z1114⟩,⟨Z2017,Z6597,Z2017,Z2017⟩,⟨Z2681,Z7212,Z2681,Z2681⟩⟩,⟨⟨Z341,Z3606,Z341,Z341⟩,⟨Z1275,(R (R (R Z5433 u32 32) u90 90) u96 96),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6830,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2832,Z7419,Z2832,Z2832⟩⟩,⟨⟨(R u43 Z532 43),Z3831,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1537,(R (R Z5762 u32 32) u96 96),Z1537,Z1537⟩,⟨(R u109 Z2314 109),(R Z6954 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2975 124),Z7517,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1830 107),(R Z6098 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),(R Z7035 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3196,(R Z7634 u88 88),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3235,(R Z7665 u88 88),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z4862 u32 32) u96 96),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1879,Z6326,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z7107 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3456,Z7790,(R u1 Z200 1)⟩,⟨Z1155,(R Z5141 u78 78),Z1155,Z1155⟩,⟨Z2053,(R Z6723 u70 70),Z2053,Z2053⟩,⟨Z2757,Z7246,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z361 16),Z3683,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1333 u28 28),(R (R Z5547 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2212 43),Z6876,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,Z7443,Z2852,Z2852⟩⟩,⟨⟨Z679,Z3887,Z679,Z679⟩,⟨Z1590,Z5789,Z1590,Z1590⟩,⟨(R u45 Z2335 45),(R (R Z6977 u70 70) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7560,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3266,(R Z7681 u88 88),(R u1 Z38 1)⟩,⟨Z1077,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z6416,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z7141,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3519,Z7820,Z265⟩,⟨Z1188,(R Z5168 u78 78),Z1188,Z1188⟩,⟨Z2069,Z6760,Z2069,Z2069⟩,⟨Z2778,Z7278,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3739,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1493,(R (R (R Z5616 u32 32) u90 90) u96 96),Z1493,Z1493⟩,⟨(R u107 Z2235 107),(R (R Z6905 u70 70) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2877,Z7474,Z2877,Z2877⟩⟩,⟨⟨Z776,Z4338,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7005 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),Z7584,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3304,Z7710,(R u1 Z89 1)⟩,⟨Z1102,(R (R (R Z5015 u32 32) u76 76) u96 96),Z1102,Z1102⟩,⟨Z1981,(R Z6492 u88 88),Z1981,Z1981⟩,⟨(R u84 Z2661 84),Z7193,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z324,Z3572,Z7845,Z324⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z5225 u32 32) u96 96),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2091,Z6812,Z2091,Z2091⟩,⟨Z2817,Z7403,Z2817,Z2817⟩⟩,⟨⟨Z478,Z3800,Z478,Z478⟩,⟨Z1515,(R (R Z5713 u32 32) u96 96),Z1515,Z1515⟩,⟨(R u107 Z2273 107),(R Z6941 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),Z7497,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4584 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R Z6052 u70 70),Z1780,Z1780⟩,⟨(R u49 Z2495 49),(R Z7023 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3179,Z7620,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3353,Z7773,(R Z162 u20 20)⟩,⟨Z1128,(R Z5107 u78 78),Z1128,Z1128⟩,⟨Z2022,Z6612,Z2022,Z2022⟩,⟨(R u113 Z2708 113),Z7221,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z345,Z3633,Z345,Z345⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z5466 u32 32) u96 96),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6849,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2836,(R Z7423 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z570 16),Z3861,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1541 u32 32),(R (R Z5767 u32 32) u96 96),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2319 109),(R Z6958 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2986 124),Z7532,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z953,(R Z4763 u78 78),Z953,Z953⟩,⟨Z1847,Z6182,Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z7047,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3200,(R Z7639 u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3241,(R Z7669 u88 88),(R u65 Z23 65)⟩,⟨Z1042,(R (R Z4867 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1884,Z6338,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z7112 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,Z7794,(R u65 Z232 65)⟩,⟨Z1159,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1159,Z1159⟩,⟨Z2057,(R Z6727 u70 70),Z2057,Z2057⟩,⟨Z2763,Z7259,Z2763,Z2763⟩⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨(R Z1382 u28 28),Z5573,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2222 43),Z6882,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2857,Z7456,Z2857,Z2857⟩⟩,⟨⟨Z688,(R (R Z4009 u32 32) u96 96),Z688,Z688⟩,⟨Z1612,Z5798,Z1612,Z1612⟩,⟨(R u45 Z2339 45),(R (R Z6981 u70 70) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3095 124),(R Z7567 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3286 u32 32) u60 60),(R Z7685 u88 88),(R u1 Z42 1)⟩,⟨Z1089,(R (R Z4917 u76 76) u78 78),Z1089,Z1089⟩,⟨Z1956,Z6430,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z7149,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3533,Z7828,Z270⟩,⟨Z1192,(R Z5176 u78 78),Z1192,Z1192⟩,⟨Z2079,(R Z6781 u88 88),Z2079,Z2079⟩,⟨Z2782,Z7282,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R (R (R Z5664 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨(R u107 Z2240 107),(R Z6912 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2888 u88 88),Z7480,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4556 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1754,(R Z5984 u88 88),Z1754,Z1754⟩,⟨Z2435,(R Z7009 u70 70),Z2435,Z2435⟩,⟨(R u109 Z3143 109),Z7599,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7721,(R u65 Z116 65)⟩,⟨Z1106,(R (R (R Z5020 u32 32) u76 76) u96 96),Z1106,Z1106⟩,⟨(R Z1991 u70 70),Z6510,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u124 Z2665 124),Z7197,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z330,Z3589,Z7851,Z330⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z5268 u32 32) u96 96),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2095,(R Z6821 u88 88),Z2095,Z2095⟩,⟨Z2821,Z7408,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3816,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1519,(R (R Z5753 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u45 Z2300 45),(R Z6945 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2956,(R Z7506 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z900,(R (R (R Z4741 u32 32) u76 76) u96 96),Z900,Z900⟩,⟨(R u43 Z1789 43),(R Z6068 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z7027 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3183,Z7624,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3373,Z7777,(R Z167 u20 20)⟩,⟨(R Z1143 u88 88),(R Z5113 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,Z6674,Z2032,Z2032⟩,⟨(R u113 Z2718 113),(R Z7229 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z349,Z3641,Z349,Z349⟩,⟨Z1312,(R (R Z5471 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2177,Z6853,Z2177,Z2177⟩,⟨Z2840,(R Z7428 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z622 45),Z3874,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z5772 u32 32) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2323 109),(R Z6963 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3019 43),Z7536,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4774 u32 32) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1856,Z6200,Z1856,Z1856⟩,⟨Z2522,Z7068,Z2522,Z2522⟩,⟨Z3204,(R Z7652 u88 88),Z3204,Z3204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,(R Z7657 u88 88),(R u1 Z4 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4833 u90 90),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1867,Z6298,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z7075,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z180,Z3388,Z7783,Z180⟩,⟨Z1148,(R (R Z5122 u78 78) u90 90),Z1148,Z1148⟩,⟨Z2046,(R Z6713 u70 70),Z2046,Z2046⟩,⟨Z2731,(R Z7235 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z354,Z3671,Z354,Z354⟩,⟨Z1317,(R (R (R Z5522 u32 32) u91 91) u96 96),Z1317,Z1317⟩,⟨Z2201,Z6863,Z2201,Z2201⟩,⟨Z2845,(R Z7433 u88 88),Z2845,Z2845⟩⟩,⟨⟨(R u109 Z657 109),Z3879,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1583,(R (R Z5778 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u109 Z2328 109),(R Z6969 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7550,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3255,(R Z7674 u88 88),(R u65 Z28 65)⟩,⟨Z1063,Z4876,Z1063,Z1063⟩,⟨Z1889,Z6372,Z1889,Z1889⟩,⟨Z2575,Z7119,Z2575,Z2575⟩⟩,⟨⟨Z251,Z3496,Z7806,Z251⟩,⟨Z1164,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨Z2062,(R Z6736 u88 88),Z2062,Z2062⟩,⟨Z2771,Z7264,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z371 16),Z3716,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1468,(R (R (R Z5608 u32 32) u90 90) u96 96),Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R Z6895 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2864,Z7462,Z2864,Z2864⟩⟩,⟨⟨Z761,(R (R (R Z4082 u32 32) u76 76) u96 96),Z761,Z761⟩,⟨(R (R Z1620 u91 91) u96 96),Z5828,(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u109 Z2361 109),(R Z6989 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z7573 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3292,Z7699,(R u65 Z64 65)⟩,⟨Z1095,(R (R (R (R Z4981 u32 32) u76 76) u90 90) u96 96),Z1095,Z1095⟩,⟨Z1966,(R Z6460 u88 88),Z1966,Z1966⟩,⟨(R (R Z2650 u20 20) u60 60),Z7162,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z305,Z3550,Z7835,Z305⟩,⟨(R Z1197 u88 88),(R Z5183 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2084,Z6790,Z2084,Z2084⟩,⟨Z2787,Z7289,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z3769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R (R (R Z5670 u32 32) u91 91) u96 96),Z1504,Z1504⟩,⟨(R u43 Z2246 43),(R Z6933 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,Z7485,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4569 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1770,(R Z6034 u70 70),Z1770,Z1770⟩,⟨(R Z2483 u80 80),(R Z7016 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3153,Z7604,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7726,(R u65 Z127 65)⟩,⟨Z1111,(R Z5068 u78 78),Z1111,Z1111⟩,⟨Z1996,Z6586,Z1996,Z1996⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7209,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z335,Z3598,Z335,Z335⟩,⟨Z1258,(R (R Z5273 u32 32) u96 96),Z1258,Z1258⟩,⟨Z2100,(R Z6826 u88 88),Z2100,Z2100⟩,⟨Z2829,Z7416,Z2829,Z2829⟩⟩,⟨⟨(R u43 Z522 43),Z3827,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1528,(R (R Z5759 u32 32) u96 96),Z1528,Z1528⟩,⟨(R u45 Z2311 45),(R Z6951 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2971,(R Z7511 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4755 u78 78) u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z1819 107),(R Z6082 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z7032 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3191,Z7629,Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3220,(R Z7662 u88 88),(R u1 Z12 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4859 u32 32) u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1876,Z6314,Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z7083 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3434,Z7787,Z194⟩,⟨Z1152,(R (R Z5133 u78 78) u91 91),Z1152,Z1152⟩,⟨Z2050,(R (R Z6719 u70 70) u88 88),Z2050,Z2050⟩,⟨Z2749,Z7240,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z358 16),Z3677,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1327,(R (R Z5544 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2205,Z6872,Z2205,Z2205⟩,⟨Z2849,Z7439,Z2849,Z2849⟩⟩,⟨⟨(R u109 Z664 109),Z3883,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1587,(R (R Z5784 u32 32) u96 96),Z1587,Z1587⟩,⟨(R u45 Z2332 45),(R (R Z6974 u70 70) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7556,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3262,(R Z7678 u88 88),(R u65 Z34 65)⟩,⟨Z1071,Z4884,Z1071,Z1071⟩,⟨(R u109 Z1924 109),(R Z6404 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3505,Z7814,Z261⟩,⟨Z1185,(R Z5160 u78 78),Z1185,Z1185⟩,⟨Z2066,(R Z6752 u88 88),Z2066,Z2066⟩,⟨Z2775,Z7272,Z2775,Z2775⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3733,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1488,(R (R (R Z5612 u32 32) u90 90) u96 96),Z1488,Z1488⟩,⟨(R u107 Z2232 107),(R Z6902 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2869,Z7469,Z2869,Z2869⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5853,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7002 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3121 45),(R Z7577 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,Z7704,(R u65 Z71 65)⟩,⟨Z1099,(R (R (R Z5012 u32 32) u76 76) u96 96),Z1099,Z1099⟩,⟨Z1972,(R Z6478 u88 88),Z1972,Z1972⟩,⟨(R (R Z2654 u20 20) u60 60),Z7172,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z320,Z3566,Z7842,Z320⟩,⟨Z1205,(R Z5189 u78 78),Z1205,Z1205⟩,⟨Z2088,(R Z6806 u88 88),Z2088,Z2088⟩,⟨Z2807,Z7398,Z2807,Z2807⟩⟩,⟨⟨Z471,Z3794,Z471,Z471⟩,⟨Z1510,(R (R Z5710 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z6938 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2924 113),Z7490,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4574 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R Z6046 u70 70),Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z7020 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3173,Z7614,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z141,Z3339,Z7769,Z141⟩,⟨Z1115,(R Z5098 u78 78),Z1115,Z1115⟩,⟨Z2018,Z6598,Z2018,Z2018⟩,⟨(R u49 Z2682 49),Z7214,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z342,Z3613,Z342,Z342⟩,⟨Z1279,(R (R (R Z5444 u32 32) u91 91) u96 96),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2833,Z7420,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z551 107),Z3842,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1538,(R (R Z5763 u32 32) u96 96),Z1538,Z1538⟩,⟨(R u109 Z2315 109),(R Z6955 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,Z7518,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z925 84),(R Z4759 u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1833,(R Z6100 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z7036 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3197,(R Z7636 u88 88),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3236,(R Z7666 u88 88),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),(R (R Z4863 u32 32) u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1880,Z6328,Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R Z7109 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3458,Z7791,(R u1 Z201 1)⟩,⟨Z1156,(R Z5143 u78 78),Z1156,Z1156⟩,⟨Z2054,(R Z6724 u70 70),Z2054,Z2054⟩,⟨Z2759,Z7247,Z2759,Z2759⟩⟩,⟨⟨Z363,Z3684,Z363,Z363⟩,⟨Z1371,(R (R Z5549 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z6877,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2853,Z7453,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z682 16),Z3888,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1591,Z5791,Z1591,Z1591⟩,⟨(R u45 Z2336 45),(R (R Z6978 u70 70) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3092 124),Z7562,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3267,(R Z7682 u88 88),(R u1 Z39 1)⟩,⟨Z1078,(R (R (R (R Z4911 u32 32) u76 76) u78 78) u96 96),Z1078,Z1078⟩,⟨Z1939,Z6420,Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z7142,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3521,Z7822,Z267⟩,⟨Z1189,(R Z5170 u78 78),Z1189,Z1189⟩,⟨Z2076,Z6763,Z2076,Z2076⟩,⟨Z2779,Z7279,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨Z1494,(R Z5645 u90 90),Z1494,Z1494⟩,⟨(R u107 Z2237 107),(R Z6908 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2878,Z7476,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4384 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1731,Z5970,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7006 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),Z7587,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3307 124),Z7713,(R u1 Z91 1)⟩,⟨Z1103,(R (R (R Z5016 u32 32) u76 76) u96 96),Z1103,Z1103⟩,⟨Z1983,Z6497,Z1983,Z1983⟩,⟨(R u124 Z2662 124),Z7194,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z325,Z3574,Z7846,Z325⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R (R Z5237 u32 32) u90 90) u96 96),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2092,Z6813,Z2092,Z2092⟩,⟨Z2818,Z7404,Z2818,Z2818⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨Z1516,(R (R Z5715 u32 32) u96 96),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6942 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2937 113),Z7499,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4588 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R (R Z6054 u70 70) u88 88),Z1781,Z1781⟩,⟨(R u49 Z2499 49),(R Z7024 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3180,Z7621,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3357,Z7774,(R Z164 u20 20)⟩,⟨Z1130,(R Z5108 u78 78),Z1130,Z1130⟩,⟨Z2025,Z6652,Z2025,Z2025⟩,⟨(R u113 Z2712 113),Z7223,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z346,Z3635,Z346,Z346⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5467 u32 32) u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2155,Z6850,Z2155,Z2155⟩,⟨Z2837,(R Z7425 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z576 16),Z3866,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1543 u32 32),(R (R Z5768 u32 32) u96 96),(R Z1543 u32 32),(R Z1543 u32 32)⟩,⟨(R u109 Z2320 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,Z7533,Z2989,Z2989⟩⟩,⟨⟨(R Z957 u20 20),(R Z4764 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1849,(R Z6186 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z7050,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3201,(R Z7640 u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3242,(R Z7670 u88 88),(R u65 Z24 65)⟩,⟨Z1044,Z4868,Z1044,Z1044⟩,⟨Z1885,Z6344,Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z7113 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3489,Z7795,(R u65 Z233 65)⟩,⟨Z1160,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨Z2058,(R Z6728 u70 70),Z2058,Z2058⟩,⟨Z2764,Z7260,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z367 16),Z3710,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1383 u28 28),Z5576,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2223 43),(R Z6886 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2858,Z7457,Z2858,Z2858⟩⟩,⟨⟨Z696,(R (R Z4010 u32 32) u96 96),Z696,Z696⟩,⟨Z1613,Z5803,Z1613,Z1613⟩,⟨(R u109 Z2356 109),(R Z6983 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7569 u88 88),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3287 u32 32) u60 60),(R Z7686 u88 88),(R u1 Z43 1)⟩,⟨Z1090,(R (R (R Z4927 u32 32) u76 76) u96 96),Z1090,Z1090⟩,⟨Z1959,Z6434,Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z7152,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z271,Z3545,Z7829,Z271⟩,⟨Z1193,(R Z5177 u78 78),Z1193,Z1193⟩,⟨Z2080,Z6782,Z2080,Z2080⟩,⟨Z2783,Z7283,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),Z3762,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1498,(R (R (R Z5665 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨(R u107 Z2241 107),(R Z6913 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2889 u88 88),Z7481,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4560 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R u16 Z2455 16),(R Z7010 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3145 109),Z7600,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7722,(R u65 Z117 65)⟩,⟨Z1107,(R Z5047 u76 76),Z1107,Z1107⟩,⟨(R Z1992 u70 70),Z6528,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u84 Z2667 84),Z7200,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z331,Z3591,Z7852,Z331⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z5269 u32 32) u96 96),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2096,(R Z6822 u88 88),Z2096,Z2096⟩,⟨Z2822,Z7410,Z2822,Z2822⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3817,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1524,(R (R Z5754 u32 32) u96 96),Z1524,Z1524⟩,⟨(R u45 Z2306 45),(R Z6946 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2965,(R Z7507 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z901,(R Z4747 u76 76),Z901,Z901⟩,⟨(R u43 Z1792 43),(R Z6070 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),(R Z7028 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3184,Z7625,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3375,Z7778,(R u84 Z173 84)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5114 u78 78),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2038,Z6676,Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z7231 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z350,Z3652,Z350,Z350⟩,⟨Z1313,(R (R Z5472 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2178,Z6855,Z2178,Z2178⟩,⟨Z2841,(R Z7429 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u45 Z625 45),Z3875,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1567 u90 90) u96 96),(R (R Z5773 u32 32) u96 96),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u109 Z2324 109),(R Z6964 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7537,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4803 u32 32) u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1858,Z6230,Z1858,Z1858⟩,⟨(R u49 Z2523 49),(R Z7070 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3205,(R Z7653 u88 88),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3210,(R Z7658 u88 88),(R u1 Z8 1)⟩,⟨(R u84 Z1018 84),(R Z4834 u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1869,(R Z6302 u88 88),Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z7076,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3401,Z7784,(R u84 Z183 84)⟩,⟨Z1149,(R (R Z5127 u78 78) u91 91),Z1149,Z1149⟩,⟨Z2047,(R Z6714 u70 70),Z2047,Z2047⟩,⟨Z2734,(R Z7236 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z355 16),Z3672,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1324,(R (R Z5532 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2202,Z6869,Z2202,Z2202⟩,⟨Z2846,Z7435,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z659 109),Z3880,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R (R Z5779 u32 32) u96 96),Z1584,Z1584⟩,⟨Z2329,(R Z6970 u70 70),Z2329,Z2329⟩,⟨(R u124 Z3080 124),Z7552,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3258,(R Z7675 u88 88),(R u65 Z30 65)⟩,⟨Z1064,Z4878,Z1064,Z1064⟩,⟨Z1890,Z6386,Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z7122,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3498,Z7807,Z255⟩,⟨Z1165,(R Z5157 u78 78),Z1165,Z1165⟩,⟨Z2063,Z6739,Z2063,Z2063⟩,⟨Z2772,Z7265,Z2772,Z2772⟩⟩,⟨⟨Z372,Z3718,Z372,Z372⟩,⟨Z1471,(R (R (R Z5609 u32 32) u90 90) u96 96),Z1471,Z1471⟩,⟨(R u107 Z2228 107),(R Z6898 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2866,Z7466,Z2866,Z2866⟩⟩,⟨⟨Z764,(R (R (R Z4083 u32 32) u76 76) u96 96),Z764,Z764⟩,⟨(R (R Z1621 u91 91) u96 96),Z5839,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2363 109),(R Z6990 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3108 45),(R Z7574 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3293,Z7700,(R u65 Z65 65)⟩,⟨Z1096,(R (R Z4986 u76 76) u90 90),Z1096,Z1096⟩,⟨Z1967,(R Z6464 u88 88),Z1967,Z1967⟩,⟨(R Z2651 u20 20),Z7169,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z308,Z3551,Z7836,Z308⟩,⟨(R Z1198 u88 88),(R Z5185 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2085,Z6792,Z2085,Z2085⟩,⟨Z2795,Z7290,Z2795,Z2795⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨Z1506,(R (R (R Z5671 u32 32) u91 91) u96 96),Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R (R Z6934 u70 70) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2895 49),Z7487,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4570 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1771,(R Z6036 u70 70),Z1771,Z1771⟩,⟨(R Z2484 u80 80),(R Z7017 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3158,Z7608,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,Z7729,(R u65 Z128 65)⟩,⟨Z1112,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1112,Z1112⟩,⟨Z2000,Z6593,Z2000,Z2000⟩,⟨(R u84 Z2673 84),Z7210,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z336,Z3601,Z336,Z336⟩,⟨Z1260,(R (R Z5275 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2101,(R Z6827 u88 88),Z2101,Z2101⟩,⟨Z2830,Z7417,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z525 43),Z3829,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1529,(R (R Z5760 u32 32) u96 96),Z1529,Z1529⟩,⟨(R u45 Z2312 45),(R Z6952 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2972 u60 60),Z7515,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z908,(R (R Z4756 u78 78) u91 91),Z908,Z908⟩,⟨(R u107 Z1827 107),(R Z6084 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R Z7033 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,Z7630,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3232,(R Z7663 u88 88),(R u1 Z14 1)⟩,⟨(R u84 Z1025 84),(R (R Z4860 u32 32) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1877,Z6316,Z1877,Z1877⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,Z7788,(R u1 Z195 1)⟩,⟨Z1153,(R (R Z5136 u78 78) u91 91),Z1153,Z1153⟩,⟨Z2051,(R Z6720 u70 70),Z2051,Z2051⟩,⟨Z2750,Z7242,Z2750,Z2750⟩⟩,⟨⟨Z359,Z3680,Z359,Z359⟩,⟨(R Z1328 u28 28),(R (R Z5545 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2206,Z6873,Z2206,Z2206⟩,⟨Z2850,Z7440,Z2850,Z2850⟩⟩,⟨⟨(R Z665 u78 78),Z3884,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1588,(R (R Z5785 u32 32) u96 96),Z1588,Z1588⟩,⟨(R u45 Z2333 45),(R (R Z6975 u70 70) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7558,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R Z7679 u88 88),Z35⟩,⟨Z1072,Z4885,Z1072,Z1072⟩,⟨(R u109 Z1925 109),Z6406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),Z7139,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3506,Z7816,Z262⟩,⟨Z1186,(R Z5161 u78 78),Z1186,Z1186⟩,⟨Z2067,Z6755,Z2067,Z2067⟩,⟨Z2776,Z7274,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3735,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1489,(R (R (R Z5613 u32 32) u90 90) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2233 107),(R Z6903 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2872,Z7471,Z2872,Z2872⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4214 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5859,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7003 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3124 45),Z7579,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u124 Z3301 124),Z7706,(R Z87 u70 70)⟩,⟨Z1100,(R (R (R Z5013 u32 32) u76 76) u96 96),Z1100,Z1100⟩,⟨Z1975,(R Z6482 u88 88),Z1975,Z1975⟩,⟨(R u124 Z2659 124),(R Z7190 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z321,Z3569,Z7843,Z321⟩,⟨Z1211,(R (R Z5212 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2089,Z6809,Z2089,Z2089⟩,⟨Z2809,(R Z7399 u88 88),Z2809,Z2809⟩⟩,⟨⟨Z472,Z3795,Z472,Z472⟩,⟨Z1513,(R (R Z5711 u32 32) u96 96),Z1513,Z1513⟩,⟨(R u107 Z2270 107),(R Z6939 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),Z7492,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4576 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R Z6048 u70 70),Z1778,Z1778⟩,⟨(R u49 Z2491 49),(R Z7021 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3176,Z7617,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z156,Z3351,Z7771,Z156⟩,⟨Z1121,(R (R (R Z5105 u32 32) u78 78) u96 96),Z1121,Z1121⟩,⟨Z2020,Z6600,Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R Z7215 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z343,Z3620,Z343,Z343⟩,⟨Z1299,(R (R Z5464 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6835,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,Z7421,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z556 107),Z3847,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,(R (R Z5764 u32 32) u96 96),Z1539,Z1539⟩,⟨(R u109 Z2316 109),(R Z6956 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2983 124),Z7519,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4760 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z7041 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3198,(R Z7637 u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,(R Z7667 u88 88),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4864 u32 32) u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1881,Z6334,Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R Z7110 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,Z7792,(R u1 Z206 1)⟩,⟨Z1157,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨Z2055,(R Z6725 u70 70),Z2055,Z2055⟩,⟨Z2760,Z7257,Z2760,Z2760⟩⟩,⟨⟨(R u16 Z364 16),Z3686,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1378,(R (R Z5550 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u43 Z2216 43),Z6879,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2855,Z7454,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z683 16),Z3889,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1592,Z5792,Z1592,Z1592⟩,⟨(R u45 Z2337 45),(R (R Z6979 u70 70) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7563,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3272,(R Z7683 u88 88),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z4915 u76 76) u78 78),Z1082,Z1082⟩,⟨Z1943,Z6422,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z7143,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3524,Z7823,Z268⟩,⟨Z1190,(R Z5172 u78 78),Z1190,Z1190⟩,⟨Z2077,Z6779,Z2077,Z2077⟩,⟨Z2780,Z7280,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R (R (R Z5653 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u107 Z2238 107),(R Z6910 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2880,Z7477,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4430 u32 32) u90 90) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1742,Z5978,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7007 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),Z7597,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3314 u96 96),Z7714,(R u1 Z100 1)⟩,⟨Z1104,(R (R (R Z5017 u32 32) u76 76) u96 96),Z1104,Z1104⟩,⟨Z1986,Z6499,Z1986,Z1986⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7195,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z328,Z3575,Z7847,Z328⟩,⟨(R Z1224 u20 20),(R (R (R Z5248 u32 32) u91 91) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2093,Z6814,Z2093,Z2093⟩,⟨Z2819,Z7405,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3811,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1517,(R (R Z5716 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6943 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2942,(R Z7501 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4733 u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R (R Z6056 u70 70) u88 88),Z1782,Z1782⟩,⟨(R u49 Z2500 49),(R Z7025 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3181,Z7622,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3359,Z7775,(R Z165 u20 20)⟩,⟨Z1139,(R Z5109 u78 78),Z1139,Z1139⟩,⟨Z2028,Z6666,Z2028,Z2028⟩,⟨(R u113 Z2713 113),Z7226,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z3637,Z347,Z347⟩,⟨(R Z1305 u90 90),(R (R Z5468 u32 32) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,⟨Z2838,(R Z7426 u88 88),Z2838,Z2838⟩⟩,⟨⟨(R Z589 u28 28),Z3868,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1545 u32 32),(R (R Z5769 u32 32) u96 96),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 Z2321 109),(R Z6960 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2997 u90 90),Z7534,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4766 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1850,(R Z6188 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z7051,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3202,(R Z7641 u88 88),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R Z7671 u88 88),(R u65 Z25 65)⟩,⟨Z1046,Z4869,Z1046,Z1046⟩,⟨Z1886,Z6348,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z7114 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3491,Z7796,(R u65 Z237 65)⟩,⟨Z1161,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨Z2059,(R Z6729 u70 70),Z2059,Z2059⟩,⟨Z2768,Z7261,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z368 16),Z3712,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1385 u28 28),(R (R (R (R Z5588 u32 32) u90 90) u91 91) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2224 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2859,Z7458,Z2859,Z2859⟩⟩,⟨⟨Z724,(R (R Z4011 u32 32) u96 96),Z724,Z724⟩,⟨Z1614,Z5807,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R Z6986 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7570 u88 88),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3289 u32 32) u60 60),(R Z7687 u88 88),(R u1 Z44 1)⟩,⟨Z1091,(R (R (R Z4956 u32 32) u76 76) u96 96),Z1091,Z1091⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z7155,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z3546,Z7831,Z272⟩,⟨Z1194,(R Z5178 u78 78),Z1194,Z1194⟩,⟨Z2081,Z6784,Z2081,Z2081⟩,⟨Z2784,Z7285,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R (R (R Z5666 u32 32) u91 91) u96 96),Z1499,Z1499⟩,⟨Z2242,(R Z6915 u70 70),Z2242,Z2242⟩,⟨(R Z2890 u88 88),Z7482,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4564 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨Z2456,(R Z7012 u70 70),Z2456,Z2456⟩,⟨(R u109 Z3147 109),Z7601,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7723,(R u65 Z118 65)⟩,⟨Z1108,(R Z5059 u78 78),Z1108,Z1108⟩,⟨(R Z1993 u70 70),Z6532,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7201,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z332,Z3593,Z332,Z332⟩,⟨Z1254,(R (R Z5270 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2097,(R Z6823 u88 88),Z2097,Z2097⟩,⟨Z2823,(R Z7411 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3823,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1525,(R (R Z5755 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u45 Z2307 45),(R (R Z6947 u70 70) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2966,(R Z7508 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z904 u20 20),(R Z4751 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u43 Z1793 43),(R Z6072 u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2508 113),(R Z7029 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3186,Z7626,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z174,Z3378,Z7779,Z174⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z5115 u78 78) u90 90) u91 91),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2041,Z6688,Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z7232 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z351,Z3653,Z351,Z351⟩,⟨Z1314,Z5473,Z1314,Z1314⟩,⟨Z2196,Z6857,Z2196,Z2196⟩,⟨Z2842,(R Z7430 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u45 Z627 45),Z3876,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R Z5774 u32 32) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2325 109),(R Z6966 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7538,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4805,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1859,Z6232,Z1859,Z1859⟩,⟨(R u49 Z2524 49),Z7071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3206,(R Z7654 u88 88),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R Z7659 u88 88),(R u1 Z9 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z4839 u32 32) u91 91) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1870,(R Z6304 u88 88),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z7079,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3417,Z7785,(R u84 Z186 84)⟩,⟨Z1150,(R (R (R (R Z5128 u32 32) u78 78) u91 91) u96 96),Z1150,Z1150⟩,⟨Z2048,(R Z6716 u70 70),Z2048,Z2048⟩,⟨Z2746,(R Z7237 u88 88),Z2746,Z2746⟩⟩,⟨⟨Z356,Z3674,Z356,Z356⟩,⟨Z1325,(R (R Z5542 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2203,Z6870,Z2203,Z2203⟩,⟨Z2847,Z7436,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z660 109),Z3881,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,(R (R Z5781 u32 32) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2330 45),(R (R Z6971 u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7554,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3260,(R Z7676 u88 88),(R u65 Z31 65)⟩,⟨Z1065,Z4879,Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z6388,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z7126,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3500,Z7808,Z256⟩,⟨Z1166,(R Z5158 u78 78),Z1166,Z1166⟩,⟨Z2064,Z6742,Z2064,Z2064⟩,⟨Z2773,Z7268,Z2773,Z2773⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨Z1477,(R (R (R Z5610 u32 32) u90 90) u96 96),Z1477,Z1477⟩,⟨(R u107 Z2229 107),(R Z6899 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2867,Z7467,Z2867,Z2867⟩⟩,⟨⟨Z767,(R (R (R Z4084 u32 32) u76 76) u96 96),Z767,Z767⟩,⟨(R (R Z1623 u91 91) u96 96),Z5842,(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R Z2381 u78 78),(R Z6991 u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3115 45),(R Z7575 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3295 124),Z7702,(R u65 Z69 65)⟩,⟨Z1097,(R (R (R (R Z4992 u32 32) u76 76) u91 91) u96 96),Z1097,Z1097⟩,⟨Z1969,(R Z6465 u88 88),Z1969,Z1969⟩,⟨(R (R Z2652 u20 20) u60 60),Z7170,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z309,Z3553,Z7837,Z309⟩,⟨(R Z1199 u88 88),(R Z5186 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2086,Z6797,Z2086,Z2086⟩,⟨Z2796,Z7291,Z2796,Z2796⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨Z1507,(R (R Z5708 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u43 Z2249 43),(R Z6935 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),Z7488,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4571 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R Z6042 u70 70),Z1772,Z1772⟩,⟨(R Z2485 u80 80),(R Z7018 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3165,Z7612,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,Z7731,(R u65 Z130 65)⟩,⟨Z1113,(R Z5094 u78 78),Z1113,Z1113⟩,⟨Z2006,Z6596,Z2006,Z2006⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7211,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z340,Z3602,Z340,Z340⟩,⟨Z1261,(R (R Z5276 u32 32) u96 96),Z1261,Z1261⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6828 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2831,Z7418,Z2831,Z2831⟩⟩,⟨⟨(R u43 Z531 43),Z3830,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1536,(R (R Z5761 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u109 Z2313 109),(R Z6953 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2973 124),Z7516,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4757 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1828 107),(R Z6086 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),(R Z7034 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3195,Z7632,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3234,(R Z7664 u88 88),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R Z4861 u32 32) u96 96),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1878,Z6320,Z1878,Z1878⟩,⟨(R u113 Z2549 113),Z7098,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3439,Z7789,(R u1 Z199 1)⟩,⟨Z1154,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1154,Z1154⟩,⟨Z2052,(R Z6722 u70 70),Z2052,Z2052⟩,⟨Z2754,Z7243,Z2754,Z2754⟩⟩,⟨⟨Z360,Z3682,Z360,Z360⟩,⟨(R Z1330 u28 28),(R (R Z5546 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2210 43),Z6874,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2851,Z7442,Z2851,Z2851⟩⟩,⟨⟨Z676,Z3885,Z676,Z676⟩,⟨Z1589,(R (R Z5788 u32 32) u96 96),Z1589,Z1589⟩,⟨(R u45 Z2334 45),(R (R Z6976 u70 70) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),Z7559,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3264,(R Z7680 u88 88),(R u1 Z36 1)⟩,⟨Z1076,Z4894,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z6414,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),Z7140,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3517,Z7817,Z263⟩,⟨Z1187,(R Z5166 u78 78),Z1187,Z1187⟩,⟨Z2068,Z6758,Z2068,Z2068⟩,⟨Z2777,Z7277,Z2777,Z2777⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3737,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1490,(R (R (R Z5615 u32 32) u90 90) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z6904 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2874,Z7472,Z2874,Z2874⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4216 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5954 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7004 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3125 45),Z7583,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3302 124),Z7708,Z88⟩,⟨Z1101,(R (R (R Z5014 u32 32) u76 76) u96 96),Z1101,Z1101⟩,⟨Z1980,(R Z6490 u88 88),Z1980,Z1980⟩,⟨Z2660,Z7191,Z2660,Z2660⟩⟩,⟨⟨Z323,Z3570,Z7844,Z323⟩,⟨Z1217,(R Z5222 u90 90),Z1217,Z1217⟩,⟨Z2090,Z6811,Z2090,Z2090⟩,⟨Z2815,Z7402,Z2815,Z2815⟩⟩,⟨⟨Z475,Z3799,Z475,Z475⟩,⟨Z1514,(R (R Z5712 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6940 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2930 113),Z7496,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4582 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R Z6050 u70 70),Z1779,Z1779⟩,⟨(R u49 Z2493 49),(R Z7022 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3177,Z7618,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z159,Z3352,Z7772,Z159⟩,⟨Z1126,(R Z5106 u78 78),Z1126,Z1126⟩,⟨Z2021,Z6610,Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z7218,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z3632,Z344,Z344⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5465 u32 32) u96 96),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6848,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2835,Z7422,Z2835,Z2835⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3854,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1540 u32 32),(R (R Z5766 u32 32) u96 96),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2317 109),(R Z6957 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2984 124),Z7531,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z936,(R Z4761 u78 78),Z936,Z936⟩,⟨Z1841,Z6134,Z1841,Z1841⟩,⟨(R u113 Z2517 113),Z7044,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3199,(R Z7638 u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3239,(R Z7668 u88 88),(R u65 Z22 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4866 u32 32) u96 96),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1882,Z6336,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z7111 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3465,Z7793,(R u65 Z231 65)⟩,⟨Z1158,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨Z2056,(R Z6726 u70 70),Z2056,Z2056⟩,⟨Z2762,Z7258,Z2762,Z2762⟩⟩,⟨⟨Z365,Z3707,Z365,Z365⟩,⟨(R Z1381 u28 28),Z5566,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2217 43),Z6880,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2856,Z7455,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z685 16),Z3890,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1596 u32 32),Z5797,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u45 Z2338 45),(R (R Z6980 u70 70) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7564,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3278,(R Z7684 u88 88),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z4916 u76 76) u78 78),Z1083,Z1083⟩,⟨Z1955,Z6426,Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z7144,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3525,Z7825,Z269⟩,⟨Z1191,(R Z5173 u78 78),Z1191,Z1191⟩,⟨Z2078,Z6780,Z2078,Z2078⟩,⟨Z2781,Z7281,Z2781,Z2781⟩⟩,⟨⟨Z429,Z3759,Z429,Z429⟩,⟨Z1496,(R (R (R Z5663 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨(R u107 Z2239 107),(R Z6911 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2883,Z7478,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4514 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1743,(R Z5982 u88 88),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7008 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3141 109),Z7598,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7718,(R u65 Z115 65)⟩,⟨Z1105,(R (R (R Z5019 u32 32) u76 76) u96 96),Z1105,Z1105⟩,⟨Z1990,Z6500,Z1990,Z1990⟩,⟨(R u84 Z2664 84),Z7196,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z329,Z3578,Z7850,Z329⟩,⟨(R Z1225 u32 32),(R (R Z5258 u32 32) u96 96),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2094,(R Z6820 u88 88),Z2094,Z2094⟩,⟨Z2820,Z7406,Z2820,Z2820⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3813,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1518,Z5745,Z1518,Z1518⟩,⟨(R u45 Z2299 45),(R Z6944 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2946,(R Z7503 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z883,(R (R Z4738 u76 76) u90 90),Z883,Z883⟩,⟨Z1784,(R Z6066 u70 70),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z7026 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3182,Z7623,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3372,Z7776,(R Z166 u20 20)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5110 u78 78),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2029,Z6672,Z2029,Z2029⟩,⟨(R u113 Z2714 113),(R Z7227 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z348,Z3639,Z348,Z348⟩,⟨(R Z1306 u91 91),(R (R Z5469 u32 32) u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2176,Z6852,Z2176,Z2176⟩,⟨Z2839,(R Z7427 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨Z1554,(R (R Z5770 u32 32) u96 96),Z1554,Z1554⟩,⟨(R u109 Z2322 109),(R Z6962 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3018 43),Z7535,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4767 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,Z6198,Z1853,Z1853⟩,⟨(R u113 Z2521 113),Z7052,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3203,(R Z7642 u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3250,(R Z7672 u88 88),(R u65 Z26 65)⟩,⟨Z1056,Z4871,Z1056,Z1056⟩,⟨Z1887,Z6350,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z7116 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3493,Z7798,(R u65 Z239 65)⟩,⟨Z1162,(R (R (R Z5153 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨Z2060,(R Z6730 u70 70),Z2060,Z2060⟩,⟨Z2769,Z7262,Z2769,Z2769⟩⟩,⟨⟨Z369,Z3713,Z369,Z369⟩,⟨Z1466,(R (R (R Z5598 u32 32) u90 90) u96 96),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6890 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2860,Z7459,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4012 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1618,Z5818,Z1618,Z1618⟩,⟨(R u109 Z2358 109),(R Z6987 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7571 u88 88),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3290 u32 32) u60 60),Z7697,(R u1 Z45 1)⟩,⟨Z1093,(R (R (R Z4969 u32 32) u76 76) u96 96),Z1093,Z1093⟩,⟨Z1964,Z6442,Z1964,Z1964⟩,⟨Z2626,Z7157,Z2626,Z2626⟩⟩,⟨⟨Z273,Z3547,Z7833,Z273⟩,⟨(R Z1195 u88 88),(R Z5179 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2082,Z6786,Z2082,Z2082⟩,⟨Z2785,Z7286,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z443 65),Z3765,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,(R (R (R Z5667 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨(R u43 Z2243 43),(R Z6916 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2891 u88 88),Z7483,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4567 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1768,Z6006,Z1768,Z1768⟩,⟨Z2478,(R Z7014 u70 70),Z2478,Z2478⟩,⟨(R u109 Z3150 109),Z7602,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,Z7724,(R u65 Z125 65)⟩,⟨Z1109,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1109,Z1109⟩,⟨(R Z1994 u70 70),Z6574,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u84 Z2670 84),(R Z7203 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z333,Z3595,Z333,Z333⟩,⟨Z1255,(R (R Z5271 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2098,(R Z6824 u88 88),Z2098,Z2098⟩,⟨Z2827,Z7412,Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3825,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1526,(R (R Z5756 u32 32) u96 96),Z1526,Z1526⟩,⟨(R u45 Z2309 45),(R Z6948 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2967 u60 60),(R Z7509 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4753 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u107 Z1815 107),(R Z6074 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),(R Z7030 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3188,Z7627,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3380,Z7781,(R u84 Z177 84)⟩,⟨(R Z1146 u70 70),(R (R (R (R Z5117 u32 32) u78 78) u90 90) u96 96),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2043,Z6706,Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z7233 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z352,Z3654,Z352,Z352⟩,⟨Z1315,Z5484,Z1315,Z1315⟩,⟨Z2197,Z6858,Z2197,Z2197⟩,⟨Z2843,(R Z7431 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u45 Z628 45),Z3877,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R Z5775 u32 32) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2326 109),(R Z6967 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7542,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4816 u32 32) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1864,Z6294,Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z7073,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3207,(R Z7655 u88 88),Z3207,Z3207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37633 ok37633)
