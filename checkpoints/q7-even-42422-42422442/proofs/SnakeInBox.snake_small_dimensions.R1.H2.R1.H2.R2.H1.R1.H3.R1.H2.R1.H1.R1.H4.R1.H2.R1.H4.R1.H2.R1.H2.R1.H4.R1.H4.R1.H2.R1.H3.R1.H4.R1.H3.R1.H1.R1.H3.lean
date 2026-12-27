import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s19170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116971880478507024) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1008901980485582894) (lf 1400875) (lf 1400875)) (node (lf 680007) (lf 8707745989688981749780) (lf 680007) (lf 680007)) (lf 17249059064)) (node (node (lf 7379454317793297612932) (lf 7822176175558769311768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12282388627) (lf 954875276826345530) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 8707718987882426777656) (lf 14832804045) (lf 14832804045)) (lf 3359055)) (node (node (lf 1253525) (lf 954849988058644510) (lf 1253525) (lf 1253525)) (node (lf 69823216705583) (lf 954875279510765644) (lf 69823216705583) (lf 69823216705583)) (lf 15503777959) (lf 878301992559493136)) (node (node (lf 319523) (lf 1008898681950699560) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 6789194527430081380360) (lf 59928551710789) (lf 59928551710789)) (lf 16712130743) (lf 1597504))) (node (node (node (lf 1409392645) (lf 100065222246416) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 139649654702126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777753) (lf 7231952429390097743908) (lf 1777753) (lf 1777753)) (lf 3408159)) (node (node (lf 43433863553039) (lf 8264961083723387158552) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638441930791) (lf 918844280247222336) (lf 34638441930791) (lf 34638441930791)) (lf 1013431976714764496) (lf 3391835)) (node (node (lf 12282159251) (lf 9371765731446508404766) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (lf 7449960491) (lf 10939990040)) (node (node (lf 88859811084653856798556166) (lf 136350717116456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 882795691481792524) (lf 1695823) (lf 1695823)) (lf 141303956283625) (lf 15033983072))) (node (node (node (lf 10134560903) (lf 79173159223312) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 109963377180726) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711950553) (lf 6789194546121779052586) (lf 16711950553) (lf 16711950553)) (lf 3359023)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 35737953443865) (lf 1008919572671742016) (lf 35737953443865) (lf 35737953443865)) (lf 1990891) (lf 3342703)) (node (node (lf 972878684850651272) (lf 7600959365160463040542) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172895966150788) (lf 950356287928270862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906717900) (lf 1116982328389730334)) (node (node (lf 31339370061863) (lf 927851479636181036) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750395977) (lf 1098975073886666764) (lf 53331750395977) (lf 53331750395977)) (lf 14020102025499227619436) (lf 7526956208386795044880))) (node (node (node (lf 84122371432583) (lf 9371954874934276915216) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189365777) (lf 12214829110) (lf 26941189365777) (lf 26941189365777)) (node (lf 2056403) (lf 8560090987698906873904) (lf 2056403) (lf 2056403)) (lf 3506497)) (node (node (lf 114358941237384) (lf 1008889887736987672) (lf 114358941237384) (lf 114358941237384)) (node (lf 11585104751532957909018) (lf 112163608428616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638241477) (lf 3473789)) (node (node (lf 999903581552459918) (lf 1144001175227432990) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455598217) (lf 792708304429219848) (lf 114912455598217) (lf 114912455598217)) (lf 16846315699) (lf 100066497396790)) (node (node (lf 92919941079177) (lf 15033172012) (lf 92919941079177) (lf 92919941079177)) (node (lf 1745107) (lf 7010555459613533536270) (lf 1745107) (lf 1745107)) (lf 9445881521099733975230) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 783705504295010320) (lf 1106053) (lf 1106053)) (node (lf 128654538793122) (lf 9150485876150976970798) (lf 128654538793122) (lf 128654538793122)) (node (lf 1777875) (lf 6494019616045590200356) (lf 1777875) (lf 1777875)) (lf 3162371)) (node (node (lf 10403045515) (lf 918817891967926296) (lf 10403045515) (lf 10403045515)) (node (lf 1466517) (lf 13825065018) (lf 1466517) (lf 1466517)) (node (lf 778319) (lf 8781713129760258621496) (lf 778319) (lf 778319)) (lf 3539279)) (node (node (lf 14295441557) (lf 1144001175226777630) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833775) (lf 1008918475039309900) (lf 140200551833775) (lf 140200551833775)) (lf 13282196222757368004648) (lf 1008913528579162128)) (node (node (lf 1368227) (lf 7822338313941447966760) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 9445588724443871952904) (lf 51132458639373) (lf 51132458639373)) (lf 9372063017957968363702) (lf 13691543628))) (node (node (node (lf 4630683653) (lf 79169132642320) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 954863182198292534) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973385241) (lf 9445588739837034741796) (lf 5973385241) (lf 5973385241)) (lf 3195173)) (node (node (lf 96217938927759) (lf 918817891968040984) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642841255) (lf 13422362688) (lf 105015642841255) (lf 105015642841255)) (lf 827459) (lf 3375457)) (node (node (lf 1253401) (lf 954849988058759198) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 756694358199435294)) (node (node (lf 127005875364007) (lf 954858784151683116) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 1062940778772611084) (lf 114912858267791) (lf 114912858267791)) (lf 9187586568371679461560) (lf 16644595832))) (node (node (node (lf 13355835527) (lf 9150485859658302554128) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746027) (lf 8265060179407863906358) (lf 131404458746027) (lf 131404458746027)) (node (lf 16711884953) (lf 9002803834970951778346) (lf 16711884953) (lf 16711884953)) (lf 3162419)) (node (node (lf 1140957193) (lf 112160387203096) (lf 1140957193) (lf 1140957193)) (node (lf 12416639145) (lf 14227767360) (lf 12416639145) (lf 12416639145)) (lf 1990819) (lf 3252619)) (node (node (lf 1269907) (lf 8265060166213724373022) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 950356289807319082) (lf 13490512007) (lf 13490512007)) (lf 110621361574202983892762670) (lf 13087604776)) (node (node (lf 57727112241161) (lf 927853678659469356) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573325) (lf 1071957873766367244) (lf 123709085573325) (lf 123709085573325)) (lf 14020102025498824900700) (lf 684626316519211024))) (node (node (node (lf 84122371432581) (lf 1116971880747565072) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055115281) (lf 116553870213178) (lf 26941055115281) (lf 26941055115281)) (node (lf 2056347) (lf 8707691961886615994416) (lf 2056347) (lf 2056347)) (lf 3227973)) (node (node (lf 3422740499) (lf 1116976278794076184) (lf 3422740499) (lf 3422740499)) (node (lf 35738356244527) (lf 8265096218100487585864) (lf 35738356244527) (lf 35738356244527)) (lf 16443547845) (lf 3383707)) (node (node (lf 4362330137) (lf 783718702461075496) (lf 4362330137) (lf 4362330137)) (node (lf 7969930299079227113608) (lf 6493893499862860808200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13724918087124272316500) (lf 13087719478)) (node (node (lf 128104447402121) (lf 16643981356) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 8781442890692871716878) (lf 64327403610181) (lf 64327403610181)) (lf 2105473) (lf 6715371526736136437776)))) (node (node (node (node (lf 1335431) (lf 9150368766067990708240) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 918829989817319470) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777815) (lf 9002776810074652622884) (lf 1777815) (lf 1777815)) (lf 3211529)) (node (node (lf 13624500363) (lf 1116976278525018136) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 1117009263874179130) (lf 2007225) (lf 2007225)) (lf 1827023) (lf 3473749)) (node (node (lf 1237015) (lf 8264925058224903012382) (lf 1237015) (lf 1237015)) (node (lf 139650796011694) (lf 139651667968076) (lf 139650796011694) (lf 139650796011694)) (lf 136904835899561) (lf 1116999919636250640)) (node (node (lf 10773096719422698307588) (lf 927833890537193512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344827939109294114947084) (lf 828740400519954444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926621122617) (lf 13826023502))) (node (node (node (lf 13221568645) (lf 1116971880478621712) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 1144014369366425654) (lf 61027123585063) (lf 61027123585063)) (node (lf 8120901705) (lf 6789167522324991524902) (lf 8120901705) (lf 8120901705)) (lf 3326245)) (node (node (lf 113810124955787) (lf 83571205685272) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 927853678659469376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925349) (lf 3490145)) (node (node (lf 3825410057) (lf 900806791725056030) (lf 3825410057) (lf 3825410057)) (node (lf 97926681115943859833552900) (lf 1117015861212676192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846250155) (lf 107212987383838)) (node (node (lf 8486285992611741450374) (lf 918834384642424876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 1062942977795899404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523849851) (lf 17047249022))) (node (node (node (lf 1122313) (lf 9150503874056812068880) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 113261912113206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1007691) (lf 8707691958588081111082) (lf 1007691) (lf 1007691)) (lf 3391803)) (node (node (lf 44533509398541) (lf 113259898847256) (lf 44533509398541) (lf 44533509398541)) (node (lf 136901614297241) (lf 123153624596544) (lf 136901614297241) (lf 136901614297241)) (lf 7047258149) (lf 3449251)) (node (node (lf 1269909) (lf 116558836432926) (lf 1269909) (lf 1269909)) (node (lf 57729796874311) (lf 950367284923760682) (lf 57729796874311) (lf 57729796874311)) (lf 140203773255855) (lf 1597484)) (node (node (lf 31338833158153) (lf 1117004865827602476) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085556937) (lf 1153051255569743884) (lf 123709085556937) (lf 123709085556937)) (lf 115457101795695841518534718) (lf 6420178585559972954128))) (node (node (node (lf 110511187370117) (lf 711652307900809240) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318457376912) (lf 8322023482) (lf 97318457376912) (lf 97318457376912)) (node (lf 6510321741) (lf 9002866888664269963312) (lf 6510321741) (lf 6510321741)) (lf 3408201)) (node (node (lf 1220629) (lf 756691603112132638) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 1008916276016054344) (lf 35738356211743) (lf 35738356211743)) (lf 7449927719) (lf 3506559)) (node (node (lf 6510092319) (lf 92363272175656) (lf 6510092319) (lf 6510092319)) (node (lf 5302231115) (lf 6493992579054663139336) (lf 5302231115) (lf 5302231115)) (lf 16712114405) (lf 1335354)) (node (node (lf 101716705222793) (lf 819750793585803310) (lf 101716705222793) (lf 101716705222793)) (node (lf 102762974726248130400632852) (lf 6493992585651732906004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70927023808609) (lf 8264898028930557345808)))) (node (node (node (node (lf 1089541) (lf 819734301314039824) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 9150593962542034059310) (lf 59926403964965) (lf 59926403964965)) (node (lf 2023623) (lf 7231916400593078714404) (lf 2023623) (lf 2023623)) (lf 3227925)) (node (node (lf 9887797105876965343236) (lf 95667712540696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098979476094877844) (lf 16643981370) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 106390194929471084095537232) (lf 3424599)) (node (node (lf 10671562903) (lf 7379517371482252951582) (lf 10671562903) (lf 10671562903)) (node (lf 4362592305) (lf 136353267253326) (lf 4362592305) (lf 4362592305)) (lf 1049465172316979368) (lf 954870333587488792)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 765702099425329164) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 113643749955258445950943288) (lf 14228676692))) (node (node (node (lf 1006706695) (lf 954842291477413904) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510351) (lf 12214337590) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564368585) (lf 8560081975002093977638) (lf 14564368585) (lf 14564368585)) (lf 3162411)) (node (node (lf 6420178585566483398790) (lf 1008889885857677336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524816023607) (lf 1117004865827602496) (lf 66524816023607) (lf 66524816023607)) (lf 1925351) (lf 3211625)) (node (node (lf 972861642219094152) (lf 10603724830) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172896167502018) (lf 116009886015530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68726792429645) (lf 1008895937332641822)) (node (node (lf 26940786663461) (lf 123151745237036) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523156041) (lf 882802288551657484) (lf 44535523156041) (lf 44535523156041)) (lf 17114816747) (lf 6715299469142098378768))) (node (node (node (lf 79791760605864921497911300) (lf 116557896908816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715618958) (lf 123157516910646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810635) (lf 9003074050948594499626) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 114908697059465) (lf 9150539907251877609496) (lf 114908697059465) (lf 114908697059465)) (node (lf 136901614182553) (lf 136347764326464) (lf 136901614182553) (lf 136901614182553)) (lf 7852564517) (lf 3375485)) (node (node (lf 4228112399) (lf 136350046027806) (lf 4228112399) (lf 4228112399)) (node (lf 99135164195684672269221896) (lf 1071972721200316458) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1144045712696787118) (lf 819750800632234030)) (node (node (lf 57728186064937) (lf 1117005965339246636) (lf 57728186064937) (lf 57728186064937)) (node (lf 941365585509941392) (lf 6494001589552452780046) (lf 941365585509941392) (lf 941365585509941392)) (lf 141304358953199) (lf 7379409277394614468624))) (node (node (node (lf 110512261243017) (lf 8264852997332330070040) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879645328) (lf 1008916274136809530) (lf 11879645328) (lf 11879645328)) (node (lf 8389369933) (lf 8781695110963702595632) (lf 8389369933) (lf 8389369933)) (lf 3375437)) (node (node (lf 10268876947) (lf 92369580261406) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956063) (lf 113263388508236) (lf 69823350956063) (lf 69823350956063)) (lf 15638257831) (lf 878288798419763216)) (node (node (lf 6510092305) (lf 11274764328) (lf 6510092305) (lf 6510092305)) (node (lf 13893197963) (lf 6494019600652427411464) (lf 13893197963) (lf 13893197963)) (lf 8523817079) (lf 116561319460928)) (node (node (lf 8560081976655523119240) (lf 1008901980485533742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9003002018649834406036) (lf 9445498659048394145812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 70926889590849) (lf 79168729874448))))) (node (node (node (node (node (lf 90119) (lf 1143993478645383184) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 11677466670) (lf 32438747504683) (lf 32438747504683)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931)) (lf 141304291852512)) (node (node (lf 1138699) (lf 92369177608216) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 1008918473160097850) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810645) (lf 9445588750832151019576) (lf 1810645) (lf 1810645)) (lf 3408207)) (node (node (lf 14295441557) (lf 1008893184392396830) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705567) (lf 9371900864724097204300) (lf 69823216705567) (lf 69823216705567)) (lf 1908841) (lf 89619861864464)) (node (node (lf 352291) (lf 11274813480) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 8560081958509419560968) (lf 42336231399437) (lf 42336231399437)) (lf 17114783987) (lf 1008916278633300040))) (node (node (node (lf 2483134469) (lf 9150404794865009737744) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 1116988373421981742) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288981) (lf 8560118002699601379364) (lf 6510288981) (lf 6510288981)) (lf 3244321)) (node (node (lf 87420906365067) (lf 100065759117336) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 927851479636181056) (lf 31339772698647) (lf 31339772698647)) (lf 1153045214564942040) (lf 3440987)) (node (node (lf 10671546503) (lf 86865714036766) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 1008922873085821012) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 10201096216)) (node (node (lf 88859811120682653817520134) (lf 11275305000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 1062939679260966924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303956283577) (lf 123156242071648))) (node (node (node (lf 11208302727) (lf 1143993478645547024) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 9150485880549023481910) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272217) (lf 7010555475006696325162) (lf 15101272217) (lf 15101272217)) (lf 3457327)) (node (node (lf 9346855575561) (lf 900803496679899160) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023593) (lf 13825065024) (lf 66524816023593) (lf 66524816023593)) (lf 1925315) (lf 3482023)) (node (node (lf 1269787) (lf 7822320294045380313118) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (lf 15906668748) (lf 1116999920575774750)) (node (node (lf 26940786663433) (lf 1008916274136809516) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 882806686598234124) (lf 53331750395921) (lf 53331750395921)) (lf 14020102025499227619420) (lf 8264825971336519286800))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622121) (lf 139650191573046) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728667) (lf 8707664940288851722288) (lf 1728667) (lf 1728667)) (lf 3522881)) (node (node (lf 114361021636750) (lf 136349643374616) (lf 114361021636750) (lf 114361021636750)) (node (lf 11585104751532957843482) (lf 918844283468480584) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638241445) (lf 3506557)) (node (node (lf 999903581552427150) (lf 11274649640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128106595131529) (lf 828737101985054728) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 1008906383028650038)) (node (node (lf 128104447402149) (lf 1117015860944044076) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 7231916388498450808846) (lf 1728707) (lf 1728707)) (lf 9445881521099197104318) (lf 9150296708473952649232)))) (node (node (node (node (lf 1138821) (lf 7527055287578597376016) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 900815591307804718) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1827033) (lf 6789167521225479897124) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 11476787339) (lf 954846689523761176) (lf 11476787339) (lf 11476787339)) (node (lf 2007219) (lf 1117005965339246650) (lf 2007219) (lf 2007219)) (node (lf 1040479) (lf 9445795916415010439224) (lf 1040479) (lf 1040479)) (lf 3375445)) (node (node (lf 1220741) (lf 6715398556030482104350) (lf 1220741) (lf 1220741)) (node (lf 140200551833759) (lf 9371954907919625748556) (lf 140200551833759) (lf 140200551833759)) (lf 13282128667113555558440) (lf 10939924496)) (node (node (lf 1400995) (lf 8265060171711282511912) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 8707745983091911983112) (lf 59928551661581) (lf 59928551661581)) (lf 2039929) (lf 13691805772))) (node (node (node (lf 4630814725) (lf 918813493921529872) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743847) (lf 1008906378532044854) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510288969) (lf 9003074047650059616292) (lf 6510288969) (lf 6510288969)) (lf 3227941)) (node (node (lf 113810124972175) (lf 954846689523875864) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651925142) (lf 1117002666804314176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942183) (lf 3408225)) (node (node (lf 1677893641) (lf 1008893184392511518) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (lf 16846282987) (lf 89620801224734)) (node (node (lf 127005338427527) (lf 11677319212) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967695) (lf 792726996127137804) (lf 131405666967695) (lf 131405666967695)) (lf 9445854497302006923448) (lf 1335420))) (node (node (node (lf 11208417415) (lf 7822338300747308433424) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 112162400469046) (lf 131403384971407) (lf 131403384971407)) (node (lf 761931) (lf 9445525692740786323498) (lf 761931) (lf 761931)) (lf 3359031)) (node (node (lf 26939175837705) (lf 9150503878454858579992) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 1117009263874179136) (lf 12416639129) (lf 12416639129)) (lf 8929278100447367282850) (lf 3375481)) (node (node (lf 1269899) (lf 112160789856286) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (lf 140203773485263) (lf 112161125400620)) (node (node (lf 31339370061861) (lf 954875276826345516) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858316945) (lf 1062953972912341004) (lf 114912858316945) (lf 114912858316945)) (lf 2089087) (lf 9371630615761105649680))) (node (node (node (lf 92918464454789) (lf 9372062961325334003728) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416605713) (lf 123151745286202) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956932425629850) (lf 7231979457584931782704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260741)) (node (node (lf 3422773267) (lf 9372062965723380514840) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244511) (lf 116561655005256) (lf 35738356244511) (lf 35738356244511)) (lf 16443547813) (lf 3408255)) (node (node (lf 6509813785) (lf 7822239234749645635624) (lf 6509813785) (lf 6509813785)) (node (lf 8560262138234951729288) (lf 6789041405042750504968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13724936101522781798484) (lf 107214598537270)) (node (node (lf 97318121808009) (lf 1015852) (lf 97318121808009) (lf 97318121808009)) (node (lf 64327135043605) (lf 9002803819577788989454) (lf 64327135043605) (lf 64327135043605)) (lf 70927023841401) (lf 756683906530738192)))) (node (node (node (node (lf 1597575) (lf 783705508321542160) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8265096203806836424750) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728711) (lf 6567833613938326896676) (lf 1728711) (lf 1728711)) (lf 3293449)) (node (node (lf 909820593553129611) (lf 1143997876691894296) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1351829) (lf 15033172026) (lf 1351829) (lf 1351829)) (lf 2089183) (lf 3490133)) (node (node (lf 3691192343) (lf 95668115193886) (lf 3691192343) (lf 3691192343)) (node (lf 139650796011678) (lf 116562057658446) (lf 139650796011678) (lf 139650796011678)) (lf 136904835670185) (lf 89619862355984)) (node (node (lf 10773348921001831055364) (lf 8265096200508301541416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114897932) (lf 738671705165299724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528306077753) (lf 1008922875703066708))) (node (node (node (lf 13221666949) (lf 79173159174160) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 918834384642506806) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973286937) (lf 7674611237864660615206) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 96217938911367) (lf 1143997876692008984) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515577) (lf 954875276826345536) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3514795)) (node (node (lf 84122774184073) (lf 918821190502973470) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 16644014200) (lf 117111747322053) (lf 117111747322053)) (lf 15772246187) (lf 107212987432990)) (node (node (lf 8486322021408760414342) (lf 1008906378532012076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 801737494051029004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389615675) (lf 139651063988348))) (node (node (node (lf 40133852274697) (lf 918813497142902800) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651750) (lf 927841587118587958) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1007643) (lf 9002839863767970807850) (lf 1007643) (lf 1007643)) (lf 3506491)) (node (node (lf 3288473609) (lf 9371873814539030609944) (lf 3288473609) (lf 3288473609)) (node (lf 12416524441) (lf 16643981376) (lf 12416524441) (lf 12416524441)) (lf 7852630117) (lf 3506553)) (node (node (lf 1810581) (lf 954849990743326750) (lf 1810581) (lf 1810581)) (node (lf 57729259970569) (lf 950373881993625642) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983758) (lf 136350381572140)) (node (node (lf 57728185999397) (lf 1144026463994478636) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724066449) (lf 1153055653616320524) (lf 114912724066449) (lf 114912724066449)) (lf 141304358985975) (lf 6715326490739862650896))) (node (node (node (lf 92919001391241) (lf 711652308303462424) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879694504) (lf 139646432968762) (lf 11879694504) (lf 11879694504)) (node (lf 8389402717) (lf 8560172052492199690288) (lf 8389402717) (lf 8389402717)) (lf 3424585)) (node (node (lf 1243006692703223812) (lf 7527028273677414498334) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823350956087) (lf 13422788680) (lf 69823350956087) (lf 69823350956087)) (lf 7986798631) (lf 3539327)) (node (node (lf 4362280977) (lf 918826688061063208) (lf 4362280977) (lf 4362280977)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (lf 16712114389) (lf 1597498)) (node (node (lf 128104984289417) (lf 819750793988456494) (lf 128104984289417) (lf 128104984289417)) (node (lf 134704470204565) (lf 7231862348601457147924) (lf 134704470204565) (lf 134704470204565)) (lf 70927023808577) (lf 92368640737296)))) (node (node (node (node (lf 872488965) (lf 7379517363785671557136) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1008901982364893230) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630359) (lf 8560081973902582349860) (lf 1630359) (lf 1630359)) (lf 3277077)) (node (node (lf 1171471) (lf 819738698957897752) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1015866) (lf 1499191) (lf 1499191)) (lf 141302345474257) (lf 3473751)) (node (node (lf 10268893319) (lf 7822239229252087496734) (lf 10268893319) (lf 10268893319)) (node (lf 4362543153) (lf 13825441870) (lf 4362543153) (lf 4362543153)) (lf 1117020816129196200) (lf 1008895936929988632)) (node (node (lf 30239724216359) (lf 9150593959243499175976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472298815690) (lf 792723697592205324) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 113643749955258445950812216) (lf 1117009268907638868))) (node (node (node (lf 2617319431) (lf 1008885487811166224) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155303) (lf 1144014369366474806) (lf 105015240155303) (lf 105015240155303)) (node (lf 16711885013) (lf 8707655927592038826022) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 7600770206283894702214) (lf 10201071640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772715033) (lf 112158508154944) (lf 31339772715033) (lf 31339772715033)) (lf 1990887) (lf 3309929)) (node (node (lf 972878684850667668) (lf 1116979577060065310) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7822338331541218279556) (lf 950352988990685192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792233005) (lf 1008913529518686238)) (node (node (lf 31338833174565) (lf 475180) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412365) (lf 1044931877552914444) (lf 53331750412365) (lf 53331750412365)) (lf 139654823035114) (lf 684626312090026000))) (node (node (node (lf 79791760605869319544422404) (lf 123154966773776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 9150593966940080570422) (lf 1450033) (lf 1450033)) (node (lf 2056413) (lf 9445795908718429044778) (lf 2056413) (lf 2056413)) (lf 3408193)) (node (node (lf 114910844559503) (lf 954846692208443416) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638576115755) (lf 1144050653250650176) (lf 34638576115755) (lf 34638576115755)) (lf 6778560549) (lf 3391869)) (node (node (lf 86441664369572064459407374) (lf 10604216350) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527523827993837576) (lf 1098994318964588586) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1144045712428351662) (lf 878301994572759086)) (node (node (lf 57727649128457) (lf 1008922871206674476) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 6494019603950962294798) (lf 1728595) (lf 1728595)) (lf 141304358953151) (lf 7526983229984559317008))) (node (node (node (lf 6198790635083801870468) (lf 86871619387416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 13422362682) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 9003056039848619868208) (lf 15101305045) (lf 15101305045)) (lf 3391821)) (node (node (lf 10268876947) (lf 783713199668428830) (lf 10268876947) (lf 10268876947)) (node (lf 34638576148511) (lf 927853681746493516) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 89619861700624)) (node (node (lf 1297071879068254224) (lf 92367298707496) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 8634004080183119200394) (lf 6789167505832317108232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147447) (lf 123156241842240)) (node (node (lf 8560118005452542083208) (lf 900815587818078254) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9002984002601856041108) (lf 8560081965106489327636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 70926889394241) (lf 918813493921415184))))) (node (node (node (node (node (lf 155655) (lf 6715398548333900709904) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 1116988373153087534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 974919) (lf 6789149506826970382372) (lf 974919) (lf 974919)) (lf 17249059040)) (node (node (lf 1006739467) (lf 819738698689380376) (lf 1006739467) (lf 1006739467)) (node (lf 1515699) (lf 13690830906) (lf 1515699) (lf 1515699)) (node (lf 1810637) (lf 8707746009480191049784) (lf 1810637) (lf 1810637)) (lf 3440975)) (node (node (lf 10268876933) (lf 10603560990) (lf 10268876933) (lf 10268876933)) (node (lf 69823216672799) (lf 123158993305676) (lf 69823216672799) (lf 69823216672799)) (lf 66527500755017) (lf 107212047908880)) (node (node (lf 417827) (lf 8265042157312772997160) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 9002803816279254106120) (lf 59928820162629) (lf 59928820162629)) (lf 17114783975) (lf 13423370312))) (node (node (node (lf 4630618117) (lf 819734305340571664) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 100059853570102) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5973385289) (lf 8707691955289546227748) (lf 5973385289) (lf 5973385289)) (lf 3277089)) (node (node (lf 113809185431691) (lf 83567179153432) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 954873077803057216) (lf 34638307680295) (lf 34638307680295)) (lf 1153045214564942032) (lf 3490139)) (node (node (lf 12282224791) (lf 900806791725006878) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 13087473688)) (node (node (lf 100617059377319) (lf 1116985074887098408) (lf 100617059377319) (lf 100617059377319)) (node (lf 100948774286038799349235726) (lf 792724797103849484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445854497302812360888) (lf 123158389555296))) (node (node (node (lf 13355786375) (lf 8265042144118633463824) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 900819989354315830) (lf 105015105904807) (lf 105015105904807)) (node (lf 16711885001) (lf 8560081977201117233194) (lf 16711885001) (lf 16711885001)) (lf 3522863)) (node (node (lf 1140973581) (lf 9371846792941266337816) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023577) (lf 1117005965339246656) (lf 66524816023577) (lf 66524816023577)) (lf 1925283) (lf 3277173)) (node (node (lf 3959676955) (lf 109961766567966) (lf 3959676955) (lf 3959676955)) (node (lf 13893181639) (lf 950352990869733412) (lf 13893181639) (lf 13893181639)) (lf 1957999) (lf 92369916002344)) (node (node (lf 57727649128487) (lf 13422362668) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 1044936275599491084) (lf 53331750363153) (lf 53331750363153)) (lf 14020102025499227553884) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 9664692240) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622097) (lf 109955995140154) (lf 35737416622097) (lf 35737416622097)) (node (lf 2056395) (lf 7010591507102250238000) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 114361021636744) (lf 10201563160) (lf 114361021636744) (lf 114361021636744)) (node (lf 1564735) (lf 7822347338732888768584) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 3539325)) (node (node (lf 8191210140077751713934) (lf 8264925063722461151272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035209) (lf 1062924286097981448) (lf 128107132035209) (lf 128107132035209)) (lf 68727597867093) (lf 1008913531129298998)) (node (node (lf 97318121824393) (lf 123153624596524) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728659) (lf 8560081961807954444302) (lf 1728659) (lf 1728659)) (lf 9445881518900173848766) (lf 711647914283483152)))) (node (node (node (node (lf 1335429) (lf 8264925050528321617936) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 8265060175009817395246) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777863) (lf 7010528450110397169700) (lf 1777863) (lf 1777863)) (lf 3318163)) (node (node (lf 13624270987) (lf 1008889885857513496) (lf 13624270987) (lf 13624270987)) (node (lf 1515685) (lf 1008922871206674490) (lf 1515685) (lf 1515685)) (node (lf 778271) (lf 9445831973799331790956) (lf 778271) (lf 778271)) (lf 3391829)) (node (node (lf 14295408773) (lf 783713200473751582) (lf 14295408773) (lf 14295408773)) (node (lf 140200551768223) (lf 136353133035596) (lf 140200551768223) (lf 140200551768223)) (lf 108807751456828358694338600) (lf 13087408144)) (node (node (lf 1466531) (lf 112161460944936) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 9445615746041636225032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 66528440393785) (lf 112161125793868))) (node (node (node (lf 10000343173) (lf 1008885487811117072) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 12214288438) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967257) (lf 9445831934216913190948) (lf 8120967257) (lf 8120967257)) (lf 3260709)) (node (node (lf 113811198713999) (lf 1008889885857628184) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076626847213796245654) (lf 109959484866624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 3825410069) (lf 10603675678) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 15033401440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 107212987269150)) (node (node (lf 6715398561535624495238) (lf 1116988373152940076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 828755793682972684) (lf 131405532684431) (lf 131405532684431)) (lf 9445854496202495295672) (lf 1597564))) (node (node (node (lf 13356032135) (lf 8265060158517142978576) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 9150503894947532996662) (lf 105015105872015) (lf 105015105872015)) (node (lf 1007709) (lf 7231952432688632627242) (lf 1007709) (lf 1007709)) (lf 3178809)) (node (node (lf 44531361882121) (lf 918817895189413912) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 1144030862041055296) (lf 16711622839) (lf 16711622839)) (lf 7315726437) (lf 3408249)) (node (node (lf 10671579283) (lf 113260301500446) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 950360687853895722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773485231) (lf 123156241842220)) (node (node (lf 26940786647049) (lf 1008918473160097836) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 1153029265336860684) (lf 123709085573321) (lf 123709085573321)) (lf 115457138711704186634616894) (lf 6198817656675055681552))) (node (node (node (lf 110510650499205) (lf 1143993478646038544) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416572945) (lf 524346) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810525) (lf 8560145030894435418160) (lf 1810525) (lf 1810525)) (lf 3293509)) (node (node (lf 12013707411) (lf 1143997876692549656) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 123158724870216) (lf 69823350956091) (lf 69823350956091)) (lf 15369543845) (lf 3441023)) (node (node (lf 4362330129) (lf 8264961092519480180776) (lf 4362330129) (lf 4362330129)) (node (lf 8560262142083443769480) (lf 8707529810309797806088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712114419) (lf 10939269178)) (node (node (lf 128104984289445) (lf 17046683692) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632900) (lf 8707691943194918322190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70927023841377) (lf 7527028265980833103888)))) (node (node (node (node (lf 1597579) (lf 9371729694952907980816) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 116559910174766) (lf 59926672416811) (lf 59926672416811)) (node (lf 2023635) (lf 6789194542823244169252) (lf 2023635) (lf 2023635)) (lf 3244301)) (node (node (lf 42334217707533) (lf 6715398552731947221016) (lf 42334217707533) (lf 42334217707533)) (node (lf 2007205) (lf 1117015860944044090) (lf 2007205) (lf 2007205)) (lf 1826975) (lf 3359063)) (node (node (lf 3691241495) (lf 819741997492781086) (lf 3691241495) (lf 3691241495)) (node (lf 139650795946142) (lf 9150593980134220103758) (lf 139650795946142) (lf 139650795946142)) (lf 1117020816129425608) (lf 107212048400400)) (node (node (lf 10773348923200854310916) (lf 116559507521576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323589) (lf 792714901499052044) (lf 130306155323589) (lf 130306155323589)) (lf 66528305946681) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 1143993478645497872) (lf 13221798021) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 954863182198341686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8120901657) (lf 6567833615037838524454) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 113810124955783) (lf 918817891968090136) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558569) (lf 1008918473160097856) (lf 35737953558569) (lf 35737953558569)) (lf 1876163) (lf 3539297)) (node (node (lf 101715094462601) (lf 954849988058808350) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111478853765) (lf 139654620758136) (lf 117111478853765) (lf 117111478853765)) (lf 1941613) (lf 900827138461597726)) (node (node (lf 8486322024707295297670) (lf 12214255660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 828759092217905164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523833403) (lf 5829855753602429288464))) (node (node (node (lf 40134926016521) (lf 113259361976336) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781442908838841073806) (lf 8265096208204882935862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825608356753915930) (lf 9445561721537805353002) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522875)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 16711622825) (lf 1015872) (lf 16711622825) (lf 16711622825)) (lf 7315693605) (lf 3187075)) (node (node (lf 14765211796) (lf 123155906297886) (lf 14765211796) (lf 14765211796)) (node (lf 57729796874249) (lf 1044951123436044330) (lf 57729796874249) (lf 57729796874249)) (lf 1144045712696983726) (lf 136352529055788)) (node (node (lf 57727112224777) (lf 1008919572671741996) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556881) (lf 6493920524759159963662) (lf 123709085556881) (lf 123709085556881)) (lf 141304358985967) (lf 711647909854298128))) (node (node (node (lf 110511187435657) (lf 7526983234382605828120) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879694480) (lf 927851479636181050) (lf 11879694480) (lf 11879694480)) (node (lf 6241820749) (lf 8707746005082144538672) (lf 6241820749) (lf 6241820749)) (lf 3457353)) (node (node (lf 10182981044251920580612) (lf 7822176178857304195102) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356146207) (lf 139651399532616) (lf 35738356146207) (lf 35738356146207)) (lf 6912794663) (lf 734170311808974864)) (node (node (lf 6509764625) (lf 954855485616898088) (lf 6509764625) (lf 6509764625)) (node (lf 15772262603) (lf 6494001586253917896712) (lf 15772262603) (lf 15772262603)) (lf 16443547861) (lf 112161125400640)) (node (node (lf 6789194545579406164104) (lf 8264961095818015064110) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9003002018649834406084) (lf 6494019607249497178132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70927023611969) (lf 756683910557270032)))) (node (node (node (node (lf 1409359877) (lf 7527091316375616405520) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 136351119769646) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023575) (lf 8707655926492527198244) (lf 2023575) (lf 2023575)) (lf 3293461)) (node (node (lf 25840603766799) (lf 7527091320773662916632) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 17046683706) (lf 31339772796967) (lf 31339772796967)) (lf 141302345441489) (lf 3490135)) (node (node (lf 12282175639) (lf 8264961087021922041886) (lf 12282175639) (lf 12282175639)) (node (lf 8657575993) (lf 139651802185806) (lf 8657575993) (lf 8657575993)) (lf 1117020815994978472) (lf 1008913529116033048)) (node (node (lf 56628540203047) (lf 1008898683830009896) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464516) (lf 828752495148040204) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 113643749955258445145505848) (lf 116561319788628))) (node (node (node (lf 2617368583) (lf 9664200720) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 7527172402059630149686) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564368537) (lf 8560118003799113007142) (lf 14564368537) (lf 14564368537)) (lf 3326251)) (node (node (lf 7600842263877932630150) (lf 1116976278525181976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 1144026463994478656) (lf 66524279136297) (lf 66524279136297)) (lf 1892547) (lf 3342697)) (node (node (lf 7969822186296669536392) (lf 86869740617758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412634141899923931268) (lf 116009885581324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307833233612) (lf 10940039198)) (node (node (lf 22542605918217) (lf 524332) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523155985) (lf 1062946276330831884) (lf 44535523155985) (lf 44535523155985)) (lf 70926889558125) (lf 684626312492679184))) (node (node (node (lf 79791760605869320014209030) (lf 9150593946049359642640) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941189365801) (lf 1008906380411404342) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810587) (lf 9445804915917683802154) (lf 1810587) (lf 1810587)) (lf 3440961)) (node (node (lf 114910844559497) (lf 9371900836136794882072) (lf 114910844559497) (lf 114910844559497)) (node (lf 11584834533905444192282) (lf 139646433460288) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906709733) (lf 3416479)) (node (node (lf 999886538786652302) (lf 139648580960286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527527676485877768) (lf 1153037514493132842) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852679219) (lf 1008913530592428078)) (node (node (lf 89462576903014139050622984) (lf 14227767340) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 696403) (lf 6567833601843698991118) (lf 696403) (lf 696403)) (lf 141304358887615) (lf 7822131135164449013776))) (node (node (node (lf 7379382255801213173892) (lf 711652312329994264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289920815357227327522) (lf 1117002666804314170) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101305037) (lf 8781713125362212110384) (lf 15101305037) (lf 15101305037)) (lf 3457357)) (node (node (lf 1220755) (lf 819741997224263710) (lf 1220755) (lf 1220755)) (node (lf 69823216705591) (lf 8265096220299510841420) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 107212047745040)) (node (node (lf 1297089471254298640) (lf 918826688061112360) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1679437) (lf 9002776794681489833992) (lf 1679437) (lf 1679437)) (lf 8523800631) (lf 123158389325888)) (node (node (lf 8560118009301034123400) (lf 918829986595995694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 974937) (lf 8707655917696434176020) (lf 974937) (lf 974937)) (lf 70926620958785) (lf 1008885487811002384))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783705503892357136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 95665833639982) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038938879508502) (lf 8560036937906308562980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249009888)) (node (node (lf 2885804043) (lf 83566776385560) (lf 2885804043) (lf 2885804043)) (node (lf 1466533) (lf 1117004865827602490) (lf 1466533) (lf 1466533)) (node (lf 794719) (lf 9003056044246666379320) (lf 794719) (lf 794719)) (lf 3457359)) (node (node (lf 117108257235077) (lf 1116979577059901470) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642808479) (lf 9150593979034708475980) (lf 105015642808479) (lf 105015642808479)) (lf 66527500509225) (lf 1008895936393117712)) (node (node (lf 1351843) (lf 109962437656616) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 8707691939896383438856) (lf 44535388872717) (lf 44535388872717)) (lf 17114783927) (lf 1008918477656555596))) (node (node (node (lf 2483200005) (lf 9371765723749927010320) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 918834384642457654) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 8707718976887310499876) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 87420906365063) (lf 900803493190123544) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 1008916274136809536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1153045214564909264) (lf 3318163)) (node (node (lf 12282159239) (lf 918821190502924318) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 14228095060) (lf 1663171) (lf 1663171)) (lf 15906726091) (lf 107212585271320)) (node (node (lf 100616656707719) (lf 95661404307500) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 828753594659684364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9445854497302812229816) (lf 1144037463741677664))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 7600977392753112088630) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564270233) (lf 8707655929791062081578) (lf 14564270233) (lf 14564270233)) (lf 3211569)) (node (node (lf 1140973577) (lf 7822338305145354944536) (lf 1140973577) (lf 1140973577)) (node (lf 11511308765289750265880) (lf 1008922871206674496) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1990851) (lf 3309941)) (node (node (lf 1302683) (lf 7822338308443889827870) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 950352991003951142) (lf 15503794375) (lf 15503794375)) (lf 69826438094895) (lf 1008898686447255592)) (node (node (lf 57728185999399) (lf 1117002666804314156) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858317001) (lf 1062950674377408524) (lf 114912858317001) (lf 114912858317001)) (lf 14020088513050675347548) (lf 9150269686876188377104))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605737) (lf 112155286831162) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663131) (lf 8560118009296671146032) (lf 1663131) (lf 1663131)) (lf 3195205)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 113263120072776) (lf 35738356244535) (lf 35738356244535)) (lf 15906676933) (lf 3359103)) (node (node (lf 2080579601) (lf 9150368779262130241576) (lf 2080579601) (lf 2080579601)) (node (lf 8560262142083443769540) (lf 1152996279987568648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13724936103172250681444) (lf 12215148598)) (node (node (lf 128104984289447) (lf 1144037459110920236) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 8707655914397899292686) (lf 1744981) (lf 1744981)) (lf 9408965512754617893054) (lf 9371657637358869921808)))) (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 9150503890549486485550) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2023641) (lf 8707628904894762926116) (lf 2023641) (lf 2023641)) (lf 3178761)) (node (node (lf 11476885643) (lf 10200907800) (lf 11476885643) (lf 11476885643)) (node (lf 1515669) (lf 14227767354) (lf 1515669) (lf 1515669)) (lf 1843423) (lf 3424597)) (node (node (lf 1745045) (lf 7527055295275178770462) (lf 1745045) (lf 1745045)) (node (lf 105015575691422) (lf 13691224140) (lf 105015575691422) (lf 105015575691422)) (lf 136904835915945) (lf 1116982327450206224)) (node (node (lf 1351717) (lf 918826691282436136) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 792711602964119564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 70926621122665) (lf 112163273277516))) (node (node (node (lf 11074084997) (lf 9664151568) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 100063880101942) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510288921) (lf 6494019617145101828134) (lf 6510288921) (lf 6510288921)) (lf 3309861)) (node (node (lf 96217938911371) (lf 10201022488) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 1144024264971190336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892581) (lf 3473761)) (node (node (lf 31337759285257) (lf 1144001175226892318) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787) (lf 89620801339422)) (node (node (lf 8486322024707362447522) (lf 1144009971319816236) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 855777391849848844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056315) (lf 17046986878))) (node (node (node (lf 7305658333200028598407) (lf 112159850332176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 918834387863830582) (lf 131403384938639) (lf 131403384938639)) (node (lf 761883) (lf 8560118005998136262698) (lf 761883) (lf 761883)) (lf 3359035)) (node (node (lf 3288473613) (lf 9371864807339775852568) (lf 3288473613) (lf 3288473613)) (node (lf 101717107875993) (lf 15033172032) (lf 101717107875993) (lf 101717107875993)) (lf 7852597349) (lf 3424633)) (node (node (lf 10671579275) (lf 8265096195010743402526) (lf 10671579275) (lf 10671579275)) (node (lf 1646665) (lf 950363986388828202) (lf 1646665) (lf 1646665)) (lf 140203773452463) (lf 1335340)) (node (node (lf 57727649128485) (lf 13690830892) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085573265) (lf 1071986461069115404) (lf 123709085573265) (lf 123709085573265)) (lf 115457138711704186097745982) (lf 711647908914774032))) (node (node (node (lf 92919001325701) (lf 711652306961285144) (lf 92919001325701) (lf 92919001325701)) (node (lf 11215908654132547092496) (lf 136347495432250) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510321749) (lf 8707718983484380266544) (lf 6510321749) (lf 6510321749)) (lf 3375433)) (node (node (lf 7748434236364146507923) (lf 6715371534432717832222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211759) (lf 9150593976835685220424) (lf 35738356211759) (lf 35738356211759)) (lf 7047274535) (lf 3473791)) (node (node (lf 6509813777) (lf 819747499480105000) (lf 6509813777) (lf 6509813777)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (lf 16443662549) (lf 123158389325882)) (node (node (lf 128104447385737) (lf 139646433460268) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762089264516544363790356) (lf 8707718964792682594318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70927023841345) (lf 7822176171160722800656)))) (node (node (node (node (lf 7158066364012550996100) (lf 819734300911386640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 123156980039726) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728663) (lf 7010555471708161441828) (lf 1728663) (lf 1728663)) (lf 3260685)) (node (node (lf 9887652990688889487364) (lf 783709901938868248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2007189) (lf 123153624596538) (lf 2007189) (lf 2007189)) (lf 1843297) (lf 3408215)) (node (node (lf 10268893331) (lf 819741997895434270) (lf 10268893331) (lf 10268893331)) (node (lf 4362592313) (lf 1008919574550937678) (lf 4362592313) (lf 4362592313)) (lf 1117020816129425576) (lf 89620398735384)) (node (node (lf 1026913085091496068) (lf 9150539916047970631720) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 990906280989769924) (lf 882786895388639244) (lf 990906280989769924) (lf 990906280989769924)) (lf 113643749955258445950943320) (lf 14228414548))) (node (node (node (lf 882795696851320965) (lf 918813493921579024) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 105015240155307) (lf 1008906378532094006) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101272277) (lf 6789194543922755797030) (lf 15101272277) (lf 15101272277)) (lf 3424553)) (node (node (lf 113811198828687) (lf 954846689523925016) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737953558553) (lf 13690830912) (lf 35737953558553) (lf 35737953558553)) (lf 1876131) (lf 3228003)) (node (node (lf 828746454143238280) (lf 1008893184392560670) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 17046683772) (lf 117111747289221) (lf 117111747289221)) (lf 68726792478797) (lf 954870333990141982)) (node (node (lf 1384489) (lf 1116992771199516716) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 855780690384781324) (lf 1712209) (lf 1712209)) (lf 17114816755) (lf 684626311150501904))) (node (node (node (lf 79790579942186610048679940) (lf 8265096187314162008080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651726) (lf 116560447045686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810643) (lf 8707718980185845383210) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 97316511015049) (lf 116558433779736) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 17046683712) (lf 16711622809) (lf 16711622809)) (lf 7852564549) (lf 3219847)) (node (node (lf 1302559) (lf 1008893186271871006) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 1062965521945559082) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1076488969238724782) (lf 13087244332)) (node (node (lf 31339370061833) (lf 13825065004) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085524113) (lf 6493992582353198022670) (lf 123709085524113) (lf 123709085524113)) (lf 141304358985919) (lf 711647910256951312))) (node (node (node (lf 110512261177481) (lf 7822131139562495524888) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318457376912) (lf 954873077803057210) (lf 97318457376912) (lf 97318457376912)) (node (lf 8389369941) (lf 8707908134668730171440) (lf 8389369941) (lf 8389369941)) (lf 3490121)) (node (node (lf 1243039678253408260) (lf 8264898036627138740254) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 69823350956079) (lf 1117002667073142856) (lf 69823350956079) (lf 69823350956079)) (lf 16040927463) (lf 878285499884830736)) (node (node (lf 6510092313) (lf 1008898681950650408) (lf 6510092313) (lf 6510092313)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (lf 1117027414004498644) (lf 112163272884288)) (node (node (lf 8560118009301034123428) (lf 954858784151781422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117540287063797563540) (lf 6789167512429386874900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70926889590881) (lf 819734300642869264)))) (node (node (node (node (lf 2483101701) (lf 8264961079325340647440) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 11677958190) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002143725928598) (lf 9002803831672416895012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3359007)) (node (node (lf 43432789811215) (lf 7822239225953552613400) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796951) (lf 136347764326458) (lf 31339772796951) (lf 31339772796951)) (lf 9445746397716005191888) (lf 3359067)) (node (node (lf 10671546515) (lf 100066161770526) (lf 10671546515) (lf 10671546515)) (node (lf 11806492703664705568816) (lf 1117005965608026190) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7315742763) (lf 10200834072)) (node (node (lf 88858040197222780681601030) (lf 9371954888128416448552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472298815684) (lf 855774093314916364) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 113643749955257345633878072) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 1116971880478670864) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 7600959378354602573878) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101272265) (lf 8707691956389057855526) (lf 15101272265) (lf 15101272265)) (lf 3457325)) (node (node (lf 7600842271574514024582) (lf 1143997876692058136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 66524279136281) (lf 954876376337989696) (lf 66524279136281) (lf 66524279136281)) (lf 1892515) (lf 3285391)) (node (node (lf 972878684850667656) (lf 1144001175226941470) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412670170696942895236) (lf 950352989393338382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906717924) (lf 13087522846)) (node (node (lf 57727112241189) (lf 918844280247222316) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 1071953475719790604) (lf 53331750412361) (lf 53331750412361)) (lf 114852675792889672658419804) (lf 7379382255796850196496))) (node (node (node (lf 79791760605869320014209028) (lf 1008885489690476560) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 35737416622125) (lf 136351656640566) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728715) (lf 9445831937515448074282) (lf 1728715) (lf 1728715)) (lf 3473729)) (node (node (lf 96766755192968) (lf 123155503644696) (lf 96766755192968) (lf 96766755192968)) (node (lf 11585104751532957909034) (lf 7822338331533634011208) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443580645) (lf 3441021)) (node (node (lf 999903581552459926) (lf 1116979577328959518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614601) (lf 1062977062656868435) (lf 114912455614601) (lf 114912455614601)) (lf 16846332147) (lf 13087653934)) (node (node (lf 97318121824421) (lf 1144030862041055276) (lf 97318121824421) (lf 97318121824421)) (node (lf 942163) (lf 6789194530728616263694) (lf 942163) (lf 942163)) (lf 9445881521099734106334) (lf 8264852992934283558928))) (node (node (node (lf 7379454313395251101828) (lf 9371657641756916432920) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11289920813158002606098) (lf 109959484866618) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843421) (lf 9003074054247129382960) (lf 1843421) (lf 1843421)) (lf 3490125)) (node (node (lf 10268876933) (lf 86865311268894) (lf 10268876933) (lf 10268876933)) (node (lf 34638576082975) (lf 116561923440716) (lf 34638576082975) (lf 34638576082975)) (lf 16577781927) (lf 819744752043212816)) (node (node (lf 303139) (lf 927833887450071080) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 9445498652451324379144) (lf 44535388921925) (lf 44535388921925)) (lf 17114800375) (lf 1335360)) (node (node (lf 8560118009301034107016) (lf 954858784151830574) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 729111) (lf 8707691946493453205524) (lf 729111) (lf 729111)) (lf 141304358969569) (lf 9664036880))))))
set_option maxRecDepth 524288 in
private def p19170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199a314c6d70c5119f6361867c8c7f1b0c31f46998da21a6231bc6d10c6d1a9636886ce8d371b7434d467b8dba19ea34fc6e90d3d193e374864e8c831ba432046578cae1b02351c6570d79184e35386128c371afc30d40078daa001a22ac6a308a91a8635284548d3f1a7c22a469b8d421152203c69b080d1a6634c84068d3b1a7420346978d2e101a0d1c181034535860a3811902bd32462bd8c9099db123c6764d39888e34e2663c2d1198d32ee1f08cba810f060c043462583121892651c4951945328624a8ca0868f06241a3420f8316083a19cc32306710cfe191833e9927062c64940ef87ca03ba0cbc187032d06ce0c481b2836b06240da42078316081a252c48f0949128624784a0836306240d841af831206ba0d6c18903590fde1f083f687f70f841fd437b864e0dea19dc32306750cf6191833c876312441d844a7891e129a1a6c325069908260c58208841b062c106420b8316082a1d7c491075d0ece24883b2876b12441da45e78926179a2efc4930bbd178e24985e2850706341414141823a05020b1c49502c5057624a815c82bf12540af45e1892617822f2c4930bc9351e21f8d46847b062411e40918316024224fc43f093d357e23f84a3891e10fc2514d5d891e11042514cb19962355a6adc031072d35660788154991f051c092830702cb12540b2443b892a323a1fcc43b09060f8408783f89aaf12140aa43f98ae60fe26aac14702a9058624a81609aa7124c092830b191d354608982a68ca3107409d46218ca21882665c4951995351e2478d469a9f1b8c33fc6b30cfd353634986e29a9719c41ab4d498146029c00b4d4788fa0f442504d41885a17dc6a04d45857a15ec2cd4d438db6170a6a0cd1b0b8534fe36685969a330b2c68c4d3d994e0c7a69dc663063d3316662831e8ce71b443394d39823201d409c4d3787722732365c59d0d961b9e374848b0dce173269ac5b509160bf42be85cc9a670af42bd859c996f12541858cb687df0f741f74d31891e128a697c507138934b62bf85a69a57106c09c46938d661a4a694c48f0886128a340c6e90d01349e13687fe87ff0ffc1fe82a699730f8465c4d25882210742d346458cca1912321c6c30c85330e1658cc29a37166c36dcd1b0db5348e668865a9a43343c2cd4d1f81fa042c00b4d1d86e611aa67fc3e10906043c67f4d1b8dba1b321aec35d0b2d3466081811d1a2f10f409d4d1587ba15941f84d13888633be08e82cb19dd326e03a8c9a9a2332740aa4d0f992e1b32686c06900c2005a685c495028e057465180a301b203e409c4d098af23302659c3e11965194636e86509a0f0f7419583ec9a0b16c466a464b8dd2192a681c6cd0b3515362a68d008d2b1ba434a84069a03160c2c284ca8d6f0f8435b4cff887a0fe2331c6650cc533f637786878d861a1a67dc04500fd33e603a8cf7820204da67ac4f90a31338e1f08ce299e702bc00b4cf18892169c20e8cef820204ea669c48f0882334a1aec40506b91b1e1f086c699db11f41ea84a0998b33143734ceb8cb20c7a674c5b90b6e132a673c3e107f1339624283cb06e60e5a1fac3e107e91ac635986b099c7040c1fc4ce189ba146266fc54d0a9e132a66ec5b30b85336e224813a998f11246634ca38246328a665c14f01460572346cccb0d19336637486e699af122c2be82f30b993356245857d060a173207fc57d05e6330207cc0ff01f2005a669c47f0945334636e86da8d1f1a3c2e186d10dbd19c634686dd0ce1333e368868e9983122c2d885ef19821734666c6db19971b743754cc9823204ea64acc950db5331e08e813a998b1ba432c4cc3823a161c1554cc18bde32fe2d885c28a87123c2a14cbd8afe15cc21d85a6997710e424183f69973120419983f68a03140427f841e996f161c2f045ad831214042d6459189ca14fa0c9c17f0325149e29386288acf164c284422f8b22159a043c521045e021c102423d847a13e40f38624845b021c1168204996b186c35f862c8d8f11ec1fc46c5888a144c2d4466d8d4e19b2326c4fb0c4d06560bf81948b5b01340d945a58b4a103c2d6460989821552003c609000d09f60c0829d04f9192636a86488c8f1774188460d8c1a1b1a1a0c323068118ce35f86c48c4b011c0d845278dae191a27dc6d50c650eb635f862480930c9402483ad09f60d32292c5250a4e11aa31cc6490daa193230ec323006a13b419f460d8c1a18721cfc6d50c710e661cf8459073132ce21c86b789060fe2334c6150d9219a2315c187006a13b40cb460b8d9218aa299c4d5004e0652048c53301220832256c60b0d6e12b22a1c47b086e12822a0c5410962150a30fc6e90c3d32c62338396813f2564431809f163132be2f585f915ad32b60ac87ce9957268c4d08565132903b60c68c9d002e03b40aa4ca9812211aa653c6cf0da2197228ec51d128919d63618674994b123c21f83d70941328e0538ca08a3b23e428389588a371474257851a96e707140dc8b729943051c0ae452d8a56154a1a4c14f002d0d1e1a38349036914ae296852b08d5327e223813c993b05240a580169937111c09f4c998d56325e36e868c992b1b74355455b830e06240fd449f891e0f4423e849e841f14bc10745598ab612e42ac414185a2112409f41378282104409b4c93811e0832648c435057e166a647c14702bd) (ReplayFast.packedGroup 6 0x379a703c5f31c0d371e23f8dc69adb11bc6b643f389d20fca16fc5b105bd35de0928d7688a710dc2294e078b6a0bb42e6c5790b9934862b28d2107d9346e2bc8d1b197d35be19184831add381617482e70eb537260a38dc88ea31d443d64517897a12d428b4e0380e614626e7c4c3096a14fc6e74e01884611dc2b285f70d1e0fc22e4c4790b911d463c5853b0ea1373e2428dce9bff040466341db8906076a1fac43708f60fd21d7c32709860c9425e83cf075e0ec26fec43708f635ba1b3c323064a12f425a843f07ae0d9c1b480770a2d37ee2dd846a8b8315942e04dcf86460c9c1ce45558af2373a1d7c0ad0aaa0eba5c1c3d3072d2dde2aa83b4839307ac0cb41c383922e0c0e18c07039a2dda1b5c323064a111c1b54df78b0e37da0edc43d03b52e0e0e48b83183606f461c4df988920f8c19285811bef047420f4379824a0aba052c0a506f20ec26b6c4230931170623b8d6d07e1114e23d83f687e70fcc19f42df8bde335a16ec2df08a60b72265c50f099511362e0844d0b9137ae08081388f7b05bc3de45f5840e082400585f49ba32cac59985ed166927be0c5820d0986005a2fac4b1032d14260bb886e89c727942fa89ee83df138c0f7802f032d07a60f48dea804f009c2848dd1032537d6317861300ad37ce59b85f5165937c627e81b2812f025c0ca41ab897a06ac00b4def808600fc12a4de59bca24fa6f6c303144937ae27c8de9808606ca023c0470359193602181ac8187030c01c8056807b193401e460b85f20bcc1768914812f182c04b4de7860a0bf44914de585f629ca6efc03b034500f601e82331bbd378e02180169bc304c402b4ddf89e206826eec5f1165925fe4c0897f077625f2312c4fd0c49064601181909bb711242d54669936a0af44f44321804a0c8433480989bb3110c67645cf8a8e173a573cae715c20efc57c4ae787760f045734133808204cc04046e98bd61ba21b1c36309c200c419f4615884a18526ebc42b077e12626eac42b08e612625bac43d00d2041c09c4b7182061b0a5b7c5110b5109f62ae827c83b7040c1fb41c98392073c0e281db16dd07260e481d5037e2dd20e4c1c916e134be4b18d2f13d102060168080972f009c0158023172d30ae1e0878a982330446158215183d3526048852f192611aa679c52f041107260e48c02997311ec21b8d308d7f15e435f46c988e21262091c5b304fd047e0da858509fa179a086c11f0d9210ec0a38161021a048c67945d1887232e21d1c54706860dc41d185d08693047c6a4811f02c6058409183489a0334042f2406b82960524031c06b00c6005a2f1c3d301c915362f0854d0bc5374e05580e29ba31a8c3184dcf8b6a1aa20a6c21f1819047e0a6811f02bd37362cd86db0b911aee30986ba9b9711942f14b7382462dca6e4c0a902c1350623e8d409b8f0f3c2524da39b4616726e2c43f07ae129a6a0c3d50949185623a832b1a8102fe05f83cf0171092e103820d049616e42f3460b8c1618526e1c53b0b8936fe2168dbe9b83026c0ad4dbf884e10d446a4dbd8aa609526ddc46f07e11aa63548498904f15e42bd88269b730cac1f74db79a9a32fa6b9c6b109311b9e213856508ee35ca19ac335021a32ea354c6e70d5136d62b2859a80fb002c03e4d4b884a352a6d9c32708d536c61f68329072d36be28885a489ef13dc6744dad883a05920a7c4431b5502c60a780b102b936ae23f8d309b5304040aa4da78db216fa6a0c3ed1a820e4a687c3ed1a1e165a6d2c5b30d3d368e34e86d29b4304546828d9f8afa1a6437646558caa1b926cec3770739366e16981369b33046c03f4345868a0eba6cbc0651b2b046c09c4d7f80ca046c6bf4d9380a204da6c8c075026d363e1b8869e9b1b103c20e81388737119c1cd4d8b89d20cfa6c4c3430d65361e2428ce506e602ce19f84e7073502be05780b3002d0d762838d3280ab0154283835c9b0b01cc09b4d838232332c65180f89b0315fc2ef46dd8afa1b72265c511099535fe22482d902790d0627683409afb046465046af8d0e1aba6bdc119027d35e60808d789a1704646854d7985ae04da20cc419076935de185815e9aeb01f401681549ae734841f84d71821e05526b7c10f07ed35b66a685be9ad702d46504d69883a057a6b3c5870616179a338c6ed02261a62140c67107d9048609082809acb0d0c1d24d6380620cea196c47f1949049e093832c993332641f64cfd890a34421d1ccfd0745352e19583ef071a350633e8690874f0e9c67e85ce9a4f11d41958d4b07dd324623f8d1096e7047c00b46e98af21b762d885cc8daf10446504281850203ba36ac4e906791b4668783ec8d9f11fc2504527821e1b22137c52704dd1b260a386c389060552360c52b0aad1afe2da85cc834b069415746bd8bee159464846b386e20e8a353c37307611996016803107ed14ce022841e865b048400b427f88e63502116c2671a4d06060c0822c8387070c5b9420582fe14ca0cfc181033d06160c2827e834306040d0418383060812190c32106590cbe190832e86630c8419843a589120e921f8c3dd07e10fb61ee83ec8933121c24c45cd891617320adc48d02b5173e24585ce8ba3122c2e843a789120e9a1d1c489074506460bf81908cab199432a46a18d661a8234ec6b30d3919de35986768c331b2430c46678dae)) (q (ReplayFast.packedGroup 6 0x1c8c38f874d0a7614dc29c85b305d605141a18371086211e42468cdd0db21b7c32786811b4a100435282e3074a100c1ef80870b2e18ec28284ac8e9b16cc23c85c50dc619fc1c683291bf917362188e0f115d15d605688ba8aab1fbc2b287f4815b05a4056453d8b0e0c242f340ad95aa15d405689bd025a14ec56485c10b6629b2056c1570aea14f471c847f086a26f40568565159102b629d8e89015a155229ec15702ce15d4539853d117e1d342e688388a7b15d421a832d15ae2b2429e8aa88aeb11fc1be8e0d1bfa10dc08785430aea0cf45c3812d02620df44de85410a762db25c3c37d08fe150c21b8dfd1c1a15d419e810f137a150429d8291170d3a2623c8dcd08062b0c1b88bff14d917361a083030dd61732743c601197129ce2d885b314e515565368a03028a0bfc2aa4ca99952081a742c57b0572166a73ece7d11bd3a0e23c881a9cef0bac73b4e81942e097c4f04e7f942e098c4cc4e7d82d22b3a35bc10f0d6d39ee2b285c28d6f15d435b4e798c0e17822aac5b308f21552359c53b04be3912200c3710d021a7c20086b29cef0bc45154e75958e0bac54642f59cea0bd417589f89ceb29ac17f8a009ce705a446f4e719cca2c9a1a5c1b5069613f41da4589897a131c2c48e3a9b7b06246de4dfb898e130c1938dfa8a2b12dc25f851496ef12d425e8514864b12f419284c3064e2dda1c0c4b7097e06240c3851503ed0d0624681450b660e0201ac035068139be02f86ea88ab1a6422a4e6d86ca146a259c4b1096616ea735cc25043a2f1a0d7c1ad035e012c2804453886e1b1c36a8452867b0d84332833c8897024423543938a5208321c7c38f08960e4a734ce61170d399e2138d149ccb14ec4ee41a78822103c156818d034d157e2af85ba898312c426085769cc7109c21a88d69c9f15ec7274e61825a04c45b6453d8af23852272c53d09c9397e2d985b11539369e2c385e497ff16cc6d28da68817102c235453d8966130429e4b8797fe04ac5c34da5891a369272ec42708622ba2720c4791c82166c29d86cd0702276a72dc529041139663588e5787761b226dfcdbf1a2a2352720ce410b35139627285769c33080c70c4e5594f2141c4bb4e538a0e11d419586d09ca3159430a41a7834e005a726c20304ba312a723c37f0d260fb22aac81b0406155270cc64f05c5348618086a8903716cc6e1412182920482369c3c10786206a2aac65505c50e4629d809507210e167238385159e04046b084710da6155451c857b085a126435686a515aa39342cd8d450566260c6648e3d087a2aa464c8ac88da70f041e18aa91a7220f235ecd831a710e167238acf1176394451c857b057e1b4c72388bb159e0e145548e51147210b423883c109321ab4352814715aa1af43618ac88aab15545364385959e22ec7298a390af60afc1c286d381e2043c56486e715a90e1615f857b15aa0e145648cb30ac6048c5364385857e15ec21684710d7a348436986b10d920e1470c4e539c8e2b3c45d8e51824a11c40ba843b194220f453680ab0aaa0eec5614555885a0b94185855515ad393e2bc8a629c9702ac6504e4795aa392c7268acf1c8e393a726c5651c9a10f45644e4f885a11c4554837d193238bc5644e479c96111c7238e4d8ac6159470e8ac89c8f392c2c58607159e24e4080837d02de20f46c889bd0a820a447234e4b959e392649c816b11750e066688c9708f2109c2b283ed0702017a64cc3c10656326424c4e478a7632322dfc53b08990e061c085be9463158c67f492f84060b8a43cc2f105d628c2305c60b10f224ba722c31f1a461132721c22d04d6258a720c6db0b7d38fe0c58c909c7b04047104dbd897e062c2628dbc9c770c941f1841e9c7322ec71bc9391c6b059c41e48bf914a248c0b388288e9b24fc45f816710851b4621386d08e8f1d340b8872a8e531ca40b8874692a7254c0b88b22847f08fc11d85e698b3076c21e86d51c3931262048417027130466088c49043e084462c4c4998fe08646244e3397820fac5ca40ef822e03ba718c409082e04ea328c40f0ca106ae0d581b29a57116c2348154831b06340c482ac8a2f1034695436b80ea145c1b5487985d621e2717c10103b6120c21e8e1d09d20cf43328e2d852204da3eec96d04ce26ca34dc149031a0a0c2638c9c86af0d5c2ccc17102f21f921abc95702da217a140c28102da05e44a742818fba05c442b405f87ba11d434d405d85020d5a000c05d0002017a1fec59907fa167a70cc5651c311b46368859e9b4b05146d24b7583b638745ba86d49c57047403982cf027d170621385c0834b0c242c3811d059e0692714c2d31b09389e17582f1102d389608d80670271388e03480611921388603c8d9a9c3f21640b689509c3b040c35b4e1b82020b4c09d4cc18af20be466045c988f210b424c86ab19a215942e44e19884e373270bc43f079a128270ac47906563482709c5631c1b11fc7064e1190fa05b43e44e0f88f215941958cdd076735341f640ad879e02b420684a0815b02b42a883b29c1b10dc0878ce6860f0494183843a9c171edc0b6886e9c1309ac18f4db9879e128420684110762119c0ae492188ea36e22a9c4bf0312062c262855304a521e617382ed12411f0e43c816d02e21f0a43cc87902f21ed2125c08b0495349e2128d26835706240d54de785e6) (ReplayFast.packedGroup 6 0x1a942e88281084e07722e8ccff0ba2158c42284311a891ca6242810105a604dc08280651a21178e0438101031e05c42c581571c520bd46e7861f0bc62cba30fc1710a6e355c0a18e7702ae1ca418f86590e8e187c223807507a604e407081111b811d1e72e865b0cba334435289650e8e11dc2b28cdd1a8a28aa3a3ce5d14aa0d74574472999fe26142e885630e521e0c1618507117d178e0808d570292052c6958dcf1c52096c31b8d0d026e36342f180df051a181c28d8e7f1332178412681c28c6f1ca4133874685eb040471480ad131629243c389cd05860bc4133831f0cba1a941708afd084e15946a242e1866a38ba0eec5651d09063e0438d1302e2021c68c816d0b16055c0c7828110c211dc2b2882d0ffa051417585b319ba1b64327897705c6080c406418f82e202b4043811d05960404328818d026e1dbc0348061031e1e9c67e8b0a831f0b2c09b806100d218ec0b880ad023a19440c680511a32162c17a875d0586051417585b3063e196432e864f0c6e25dc170827b055a06640d881dd095e12ec0c78b138aee0a624cfc5630aca38345af476f810e344c04382cb02e205b44cf8105020218ec09b870700ca1dba4cfc08702e22c4c4cf826713cd2c4e0b8810105ea099c4f0408782d205b43e28cf902d2021c23f8b7107aa33b42a18421162533e60b88e729983007c0c9496f85860ae44b740b381660e5a655c25f04d6204a082c06f020a04da541c3d50a8528364d1826713d525de1848b87198616bc13d82e092cb25dc4c9847710af159466e476f815a05b43848cfd10991d763b78cfd15050bd6165811d0b0e0634655875d05ea215c2b2847712ee05142d98cdd0db238644b1475d859604dc3ae8965015a01bc0328cfd141932ae2c58c599a562e1a42bcd19132638a40b68856970f161c1848e7896e305a4464422d845a390c3f94b6d8a7626d2368c3290a061b425afc3d7118d2c4e45788d706df15941b74aeb877236224cac47d13292b4623b8e6694f30ccc0ed49958c0234a24c3c47719810dbe23b83dd19ba1b643718da50d260dbc6d8498596e210f408181db0296052419b80171a1a36524b6c34307ba368a45fcd3d07f920e623b8cdc8d8f2b84283898c87cf0f24250435b88f21714228838c815b02b41ad83e70886040c1be81db08fe128436384e9067a38b21f3c3e707ae2b223eec13700de32421ebc0ad06b6110c23f84a106fa04041eb81db0d8e1d3671783611c590f5e056835b08fe344c08083e7088612842c5874d07ae0f3c714851b0fba123452b857b022a0df42a08aeb132a2c4c73884310a0e0d0c5af8da28fbb0b0c15c896a8e9b0f9c38f472385e228b238fc1571c3d167e0ed8c59020600c409b4305860a37b22cdc58b0c01165e195859687cf02b41ad859b0202344c1f3859f1c52185651c82bd1305167e2cd859f10790f9e056835b08fe344c080859b0b3e110c250883d07ae38a41f38aa91ca6260a2cdc59f015a166c30a856502021c7c15982c3057204dc4b7807310491c7e056835b08fe110c250859f0b361854080871f07cf159421383e707ba162c2468a6110ca2bcc2bd8115079e38a458d8cab0686141c6d1471f86b611fc2cf86150aca329443246158b36167c1ad80ad0202185415982b9026e20843b487671c451856056835b08fe04042cd859f08ea109c22184a10c2a1c8c3a68e290e3e394c70789788e3f29044c38a7b05e21c7a3a6c427108e383c417472388fe329471e88211c4e20bc3f9871f822a0a9a30ac86507ae38a45798e531345167e0b6859f0aca2b522cfc59b02da0d6c056844308fe12841db859f15aa28e415e8983137a38f404a853b0c2a2aa22cfc59b02da167c2138a3914da15ec1a08d028b3f05b456a459b86b6344c056435b86b605b45674597884e11d41f6453785860ae44b642a78af60b0c66e86d90dbe1b9432586a50cc60a9c1fe81c5063d0d6e1ad885a8a0b15947294335888e040c19a8e2503b60c8c2e644ad84ce0c7a1adc0ad095a0d6c28282b319f114160568101015a165c2cf8e29165a159421380ad088e01d409c811d1cee14142bd859b0d9a0d0454945058fba26cc29d8e4486b712b4056853706b60acc161850502023612282ce5d132626144ce8e0f12ed0d6e05681011cba02b4282871f0aca38a4578899d06562794133835b0cba2a5c202c2eb063d0d6e28386a50ce634cc2ce8a5d080a0b2c1ad471f815a167e5918e2913b6264c1338a8d1cea3a0c691831e8a0b397405685050b3d19d62bd8dcc8a0b02b4714867515e2141454b46758cea29e44e1898505d614ec1338e448ceb11d41958e0f1caa1b422cfce5d16462ba471489db132614ec283844d0db6167a282c4751c1e0cac282899c895b02b42468ad1020238a44c084ad088e364467782b3146e15ec1488e1d14d62b1c0a285b3084e159472044ad820211e41be8aa71c5e39742838ac70aca0cac1f684ad0da21a4420282b30cea0d6e6c9835a8c770b3c6c245cd993a2dc22cbc43d1c3a04041488d908aeb11e46e1453984ce0b0c18f453786fa38ba282c5070da112b62138d0e815b02b473e44038686349a200c1c312c502b604380ad11c9021e2ba816d010e02b419687c4810f15d40b6808687bf0be437440878aea02b43e288c10b9a235c2a183b7079e23444578e1306e2))) (q (q (ReplayFast.packedGroup 6 0x17445eb411f8926047c6cb81ae85b70b6c11582a513e118e631c8ca1061d18e608e8119061d174610b89aa86a70e542a042c7858e18e40c2432f803a133c1a983eb065e174428643e788fa0f9a2e3cd4f0b8d10ae21583c11d063254364482b8b6624ba40dccb708d235da026c04d036120362ff814e8fe3110c36747ef823219ce080863d85ae336a31ac125087511ee6d685e6879719941e5445388f6199422945e58afe1792301c673159d1386270833e8b5b17ec4f0404b8b5a06cc025841e8a3f147c3018a190bf22802301c5fb0bee281228fca23143617f4503403d807a064a1cfc38b0c05081610c8204830308640c040878bf2021a0c0c4d5032a189c1cf851f030106162ae8184895713440c941a1853a12aa0c1c1bb0325000e31a863d0342000c0c147c388d205923dec5ef0d191db664b876c87630f3c1d847a78276366409b44e9852233fa19eccff03b613a40818483087a04dc19e85428c1b10f419a898516e903d607383eb0aba03d4306856a8c0703d430183308f1b382c0b981690f9d03ce07380f28f0f26f40b981770ff91e0e3e188730f7a22e23bbc999134217dc4d141ff83fe07dc02181b4895713ec3248ddf095606123bac5f70bd62cba3b7c08b040d1db66ac86ae82b7051408a82fb02b507e614681f88ec310f46714667892a051c333475d8a3634bc13c8c6c8e9b11242d34745972e1d145c9802917411d16010802517e5071660a8c23038a3012385c14702c111663f78095131108262988208876302ac6dc845908ba0ec420d815c8e1304640b146d5888217fc69846d1808607940d8460b888217fc6d542d1823a1604168818c85c30b8430546cb884636ea248c42309211ae62168e5c8d5f10944904055886201521d1c3b907451a9e2458da0883310642f2469f82861a7a347c36300620cfc27485a88d1b16c42e246858ac632fa339cad70bda2b52294c529155119ae2df8a668ccf0f8c6d9463795520f1441e461f858a226a301c61b0cd5124623783ec87ef124468e4337866e0fda2e8c6670d71048607e8120878f15441a2c373078e0d122e4c6af1bad08fe184823f055d041616981048ab71a1433982f48a73045c07d81388a530efc5614517878227ea28ac5150ab513262b18e84891b0ae416288a087e700cc1f944059132097c44743cb87ee1b5467343698af21b2a1acc3cb1b0d0d5e06f80e501360edc1d242e185f221e20c7c267133103b60c780ed15a90a9e0808e2881db0b8407682a706ad03b66ec80ec85eb0d0c1dc835885c3063c55b80ed092e02b2153c18f15aa0b8417a80ed07aa063c21a82a685eb03b41708ced086e063c56442e1831e05ac17042a78aca11dc53685b3054e03c43478d1485c302b455b41cd87961a9a076c18f01da2b3a091c4b90a7d03b617081cd031e12142c581011aae26f46e7814b0292048c17a85650c0e0da409b806900c2343407684b7030e1324589436985220a345e98c2d0446085c6468c5f068314a464942f59592048e0808e2919fe34644c285630ec21db43a2857b057a048a170c1cd031e0b84239842d020238a417a856506821dd43bb8a6712fa16cc2e186e30dbe1ac435284991a8a0edc51982cb19de04846c88137081a2a8468683bf014a2ac21a0c565020226f4239842d0a7632641a085c914ca0edc22380751b22145c1b4836d05661b4217ac38515650b8667f856302060b847178d190eda36443b085b305660bd21efc6e90d1a2b421ebc48508ce356c64e43b3898a14fa1abc18f11750d06216847907ba15941a086ab1ada26f429d881b17fe391c37142f58af609fa153c4851aae119c1cb85c306520eca0e6c18f1176063c0b58ace831f05b40438865031e021c0b8848d08fe02b419681cd0202110c6ec8d131c5212844c7878d15c60b8452783cf0586141c2188b010af604544b68afa839b021c0b488e4831f021c0b4817102ae0d5c1eb87a30f4a23845848101130a38a46ab8a9712a627944ce814b02920bac21382c304ce343418f81370a2e197416586a514ba0d746998af10a06111c1e9836c810f0a9c0e6818f0b9605c40b6858b08fe02b40438443132a344c2e884a085e3109c6da42a782e20734178858b031e172c743816905ea0a9a178cd1305e10bd63008d40854f02b44cf8987118d07360c783df0de6198c0b4817102da055c0e687c30e121c1c056884d105a1ff439487f10586099c20241cd8b16063c2e5860307be1bac6688c9705f205a40b881570a7233e415382f51c52355c6e785370626052c0a4861f190618dc14689851a1a30a44b281cd171114e60788101021e235423b8dbe854f05c4056818f07be1bcc33182f919f20b2c08e863b026e19440348061031a0a9c6ab8dcf19390a9e4e68539131507762188e14831f021c0ee8443031e05c40b6815708fe02b425082f11c4e17443a68821022a0a9c385870d0e510a9e3f98e1f105e11dc2b282a68e9b110c08081db19fe35bc19b82910276046c3858c908ba3207441585d110961d1e21384770aca3a142f1c6db19b9174608081db0e9a33fa178c0ad020237641968e291c5e1b1c52582f1131a174415c831f117e19742b286a506ba2b7a2e8c267139d0d76218835c83bb021c0c7817102da055c08080ad0bc6207c3848707109a0ae417887fd0e521fc4133831f0cba) (ReplayFast.packedGroup 6 0x11fc40687f10006040409c8137023604640aa846702960a341488cff00320f446ec83c90a36008405d80f50132216401b8bfb06be0d4c09a4037813e155428388468033000c0808137052233fc146847f02aa052c14284430272046408d8c491b1a14e4689814f0bd220340948497092615040be832d0a36060400c8037067212bc258804b1926070c08f82530a3905f60018443020204e408c847f02aa052c08d87f10926125c094880d029e17a468985391b1a312409b8285051a0a4467f817d079a02ec07a809903161f84056884e8317000c22181010272046423f81550296046c3f88493092e04a4406814f0bd2344c29c8d8d189204dc142828d052233fc0be83cd0176027c07a417d8a82146c0c08037067212bc02581c302fa26820c0c51b13de0cec3a2811f0a3a06cc4d081c3035606ba0bec8f9015a25f40b687ec82b30bac391411f97f6306c63b8c4518c2081465a80f2817f13141bd4099818e03145b040218a362f0463d8c1f170a147406481d5134203b43f9400b892637da001c7f1001603c400180710462351c01040038fe2000c06c8dd9004315040c04003801603c423f8155028e118c0a7880d0886124c00180f5004214740ac809900fe1e9c0a485db051a305c0c581950eb9026600180f5029e002c078847f02aa051c40680210a3a056423385e90886125c3328031017e09641ce8099176e31ac062885907d6047c63840bf815a218c062816d17722b2c1958aaa8133053c018844308fe002c0788155028e2034010800301ea052c23387f107920e7409185db005e00c4332800908c6124c022841f023a0832010c00301ea002c078847f02aa119c23187f1101a053c73684430252125c2498bbb018a008404280bf06fa026430b83ad02fa056463685db029201fc3328031026a21620a4c11b0a6504d6639839d07d6047c63d40bf81e2114c42c8d6318e60fac63d829509ca0d7a001c00b01e211fc0aa81470296118c3f8880d029e39b42f48443092e124c2e5803f011202fc03f83a107560f241d4822700321994018802f0292176c123824d083e04d412a82a51776319c61c8c79188a06ec2788521042e152432b8002854b147412c80ad134206fc0e98c3684b31b1c586425598363054601851d038e094e4d081b3815a1b1a0a4c0f11a5614f40a481290bce16142c1865103660a0c1298291068209545cd8c1f183a306c60c8c13099e0fac12c425584aa2eec63d8c7318c231dc1f584d904b3039c1cf42559a5e09541118c7518fe30ec1f581bf08b109565e08bb9176e2e945d983eb054a06fc4b5400b8fe22034736847f02022fec005823100e200bc6978bf102aa2e5410b822317ea0d045fe423181b200fc23f807f079a0554044c089028e02ea005c443029e203423f8d1301ea002c3f88e6d02022fec0aa8b9504b2062c0c08bf117ea150410b83d11a5d060623f810102aa110c0a7880d08fe03d4689800b02021fc40a58147029209640c5823104aa0d3c196806706c20d946a38cbb0e8a0d7c190814703022ef463782db018a32b20c0c751193a06242608bab03022e92260c085018a025a190cb9b183a30640628085099a0e2c19042558a360d7c28e8d2f032a056460b4231861e177412a8def0355062e0a5846908c60404689847f092635241038c930316130c118435f97f62eec63b8c1b018a0084042809684b304042218187051a065c09d84b50455025e11184d5012d002e0808009001619940388069006200bc28d815508ce051c1068bfb18362eec63980c510b20fac63d811f073a31dc111838b0ff5083628e8d2f04b22e6c5f88c19018a21641f58c1f0982047c1068c1d069b086c604425988ce09641ce82db044608645dc8bab192613047198b271cca2bfa16dcc75177a2ff4062821710b2311c1f58c93098231fa12cc341032a0c3c2ee82550366048e2578122832b065410b8159176d06560ac8c42823f13042c840f588fe2034080819501ea01c4082802f0a362f5c5c7815517ca34bc111821717ce0d045ed40f5832a04046958d13023e2d043f8814f0886124c07a8e1b0316153c2a885d9008a107a0c5c443029e0b6c3f884930316388c12c85db083e0d7c67d42598bce096427f8de885b7124c00984bd1c7606cc2ed85d904b103d608f81011a560b6c5ea8d13101a04a408c8117046212d42638323050615dc5f18bdd17d6135c1f5802901ea1e6c39b80870ef108c60a78231045617740c54195820204dc0ca829117d5065609487f1101a04045b4813705a60d342a08be717aa00742698bd5171e0a145ee828d01e62f5c30d82230c5a06521a6cbd5003a0f4428d828517ca2f74148828d01e62fac5eb861b099e0754316819285b70404221814f1ade0b6c2ee818b069a13a409b434d88fe1d8422181010cca08ac1a642db88fe1d842b784431ade1adc08082db0cca08c41a6c29102750b6e2218d8d0272179c118800d19bd08c608d822b1c7e0624128404586be01141a6422b82363242107c4d91981062e0c4818b04a9047e68986391682110c23f820f17b236a42348151023d083e23f8da9029e18e45f0844308fe083c5f482310e1211a40a881490bce160c6c6828317ba0a944f9875b0eb2242c0b68e231c4d083e5f08b8f168217546d4814b02a2083c5ed811f17b208ac16d8bdd050e)) (q (ReplayFast.packedGroup 6 0x1963c0805f16ee14f4032847f0986005425e80131aa6199c29c80a9041606d427284010bae129406d80d91a560a4c14781f503861d22200c47f0cce10ec20886cf01b603646958293051e07d40ca84008a7b000c39281730e1914e6650870b0822175c6d5453382ee1c62291c17102f21be2286cca706b910e621c8d6e8a0b170c6688d3e89ff0c2c65b81250f85139e2118c9889c70c8c19384851705131e24a83e3090a37ea1d5c76d0d2d0d5621d83ab194106561aa8c17181a084c5cf405f8f02131c02f8727032a017c27f848f1bf21daa0cac05f09fe138c39f8145098e1e4414d8727032a14341b884890646076c001879d0a0a1ecc73784e68a1b1e3c6ec816d0e29065626384ff00be0654393405f898e1c9427f805f091e37e40d5405f89fe138c39f879100be05b4286405f8b66051424483710a46017c37582df029e17fc3d845238646076c3cc452188f20f7419584251b4a19e4345838d0b7a0fb227fc4ff0f4114363868dd90f1514162da85b30f6513fe27181710e7d138e26387ef0e49135e092801500260c1c05e8ca084570cac214822b15d604ac2ad44c7898e05a439f44c789c6131c26185bb0cce11fc26b44f781360952274c1131b3e34d2273cd35035513966a98e0489c7182c26bc1770f41134e668883887f710f41fd406d80da03921aac355043a085c6214355976e08445d742eb973a2eb410c8bc681ab0bac54e400181aa0d5400044af8a82148c29f84af09ce33942ab440786f60552084c1091a2d09a6244834307ba0cac34a84070cde1a1c13444cd8dde1a1c57544b5856e0ae4448445982e62242222c1bb18cd10661e980e287f704241fd43cd930a167a11fc587047e1b421e4c30d01521c2219ac335130a38ba1d6c16d12110e7e4e2839f075a0cb44de87ff13d205b43f78904875b0e7c2c581d4875702a4188439f873e27121d4c30d1b910e9e21385650ce90e86293888a873f26f4447832d02e61ffa134c2f500a209a21c8c30b1b4d0176212832b07720d0c02e435788ee0d5a1c7c1771121073e61e81cf186d0d5e21283f086a715fc2f284f70bc10ce61a983390c160d5a1bec46902bd0d5e1ab89bc86f700cc19d43398bd20ce4669835286730ce44de435f82d224121abc5ad13d50d4e4de89e90bf227aa1a0c47f09490cf60bc88008673138c2fd85ef13cd0c8619083bf1a6d0c864e183bb137d0b6e0b88906858f05a444742998abe16ec2b08298854b148c2c841a181ce06820f3c1e719e9072601781c880b7143435d805a845708ac35742839aee11a46b342778152323a136cb73083d09a61a1837106ad096604a853b071d09562a383a684a70dc41c842318c8a1a22115c68b0d022baa106cdcb083108162bf86c4835f0a0c14c41ab94c228b40d58a5f035e28e43b38769040a247c0b8816914b2228c08082d71c4604da102c3f914ae11dc51c81470fde228c0bb8a5908fe110465283b1094233b45208a51076e292c0aa837101e22db46a541af8356297c51c882102e605b445187ef123d06ae51c858b040a228c0ea8a59035605e441041ab8b16081445181d514b228e4043891f035e1d9c3b486bd031629040d58a4a840b28e4043891f028e06bc1028a570aca20e4371869315a203c40bb8a5908fe05cc4108ca51aae29042cb8a4a840b28e40438527123d07762418d7083ab053c0018600836733fc2d1833c835f28e42fd85ef0bf22964531860b14bd06ae21589b4832b17a40a7418b890a051c6c18154830311141b6417d819237820acc30d016e179c2328469076a106c0b2413988ee15946844135822e03ec31e411f95a617dc56a40bb823635aa001c80d000602ec08f8139088604d4080844304f204146cb815902da1c3c3888c9082b31d043a18c908273047c05d80030886203408081350272021c13c81051b2e05b43898715192104e6080844304f204146cb80650e7a324209ac1190042386c13b411f8176000c3f8814f0bd2110c06d80dd1bb20cb46be8deb023a04d408f80ed1296247c15c857b01da25144a881dd12b5047e4068443029e04d42f487f1000602ec06e8dd9079e036c6be8deb161a047c1598cf6826b0cb46ec8e2e823f047412d8b19166625645928a9902b20dc423c83dd1b4a33aa05dc0030fe2053c2f4880d092e047c06d8dd91afa02ea08fc77f000609e422181011b2e04143c08c9081eb11e4212832b07da1a44667867d0dbe0d6a04fc825010e1f4a032c7ad0e7e021c3d4403793d627a404389048007000c221847f101a04040aa8147006e027c03282d31c7a04146cb8381193a03d4135870c81eb1d543ab80870e59027e0808d13029e17a46ec832d1c5238bc50680f504ce19a404f40f59342021c47c4037829e17a424b89bd006e376405dcab7127202660568ad2806f0404221803705a638f470d810507021e04115406580ca026447c409f93ba27a44b189cf0a0a271204cc9a3010e2682032c26d10c61f840438864809708b44de8037930609a441e4021861a3582001c003101a008401b807900de01940db847f0252344c08082d302aa0e04233869b192212d426384c306462ddc2bb853f05320e740f08751187631fc5fe8c7718c631a40738593053a0b1a01bc07900de01942218d6f0206324416983808043000c00cc1011b35000e0a785e90886) (q (ReplayFast.packedGroup 6 0x236200ecb3d000a033c5a4401b87c200045a2861d000e0d845a984ed16aa00bc0028b49082a105c2048b3d01a2065c14a828d050e078403b8b5b0b522d345a582ad168e164c14e8822800f00045a2800700362d5459d8001168a0acc1498b43025e102420b813d000a2d241f08413082a0a545ad85a90b2623641f58b51112200d430e836d167a0e541108b5680372cec0008b4505660a4c5a1812f0812105c09e80051692075c1f08b3d0036078c440829516b60fac3158b5080372d1c01d801b000a2d2406581d7025e015c30780051692075c0008b45050e06845a5400580022d1414a8001168a2d6c1498001168a0014003c28d169900160028b3b168600740008b4507c2105c20482b3025e04f400381b703be07b45a38b55007613bc2678593065e2d4430e834f00b5001e0028b3b025e00045a283e10c562d441f588d6800b00045a282931686001c5a68001168a00bc0f583e1082a10240e481ef0c5613ac5aa8b5116b616a41f58593132e071c5a38e310009001e000828d168900060008b4d051e00ca002c3e307ca0624021801708c6117c03d80d70125000600f8b3d0046016459d81d1000a2d54255862f0c2600cc5aa8b3b0566105420b8409052e2d6c2d4859301862cfc09f80c9026200043e380db16a5001602c8b3b03a22cf4011801f000a2d1c11e8b3f0072021400380c38262030a003c17f0c1e18443148193041e12a45ad800705160a5c5a580e71685016600f8005168e0624159846308c2117c1f183e107ca105420b84570086079402c81d316aa13e411e836303d206c40498b51047e08ec00b8b4f02ca0aac016828b16862d6c1f580cd09ba079c2a08365072d03365a88b3d08be0f8422b8b57073a0e2c5408b030606251a02cc01f000a2d1c0f280430312118c22f83e307ca00cc14b802d002e016411e809280b32d6c159841508122d542d48593134100ce231845702a9007e5a481cb06362cf410e80cf04de0642002c1bb07c2060c3178613000a136c26c84d116a22d6c5aa8363167a2cec011803b0192016402b834f025e0fcc5a14005967a06ec15081830c4e13ec324862f003e2d44015862d0c3618cc336800516b60a2c5a58297168604b4079400585ca06641598b3907b6105420b803316860a241568b4b053a06142ae827d01d2001407581a3033e13c427a8227019a13cc5ac83e90d3a194c17185b3045e191c5ae40cd86620e0c1c4856b0ad216cc2c6859508a900ce09683eb01ed007e3178613167a007c31886a303760f84066803316760d8c1b08b551b1613bc2b38b5a8067008c0dd803b02f9007e018803316762d0c01d80c9003d033659e802303762d4c19d803100662cec5a1803b019a007a19dcb53167a18c4351862f0c26117c1f0845707a62d54277850b069e02cc19d43d387c20d8c2708b3b069e00ec1e94183830606641598415082e13645ad828b055a2d2c14e81aa854306641598415082e0abc5a782a10355060e0c18023167906f6204840a803f06f400f812f1bea060a109c4bd043a08841098c0e897b12f45d18211176112f610a821f173111ee16182b911dd11c655a894902da2132229c4251a0d111659a84398bde2cca218caf70bf62bba200c48501650fee43485ef10d50fd658485f915690f4e0668058877b15942cb43af8eda1baa04bc023012d0e9601184c086d70b5c67840c38036030a119c479046501b61e9806c80bb11d402e4367886e114a19bc47109cd0c961928014860b0ebc00a426184ca09844de424f87c637ea0e7c4751a95071617c83048383093c31241bf89020cda0dcc1bf037207140e081c7183506fe0df81cf0396074c61c41bf980a300c0ec8c06837306e40df844484a71254235841702bd06be2d081ae84670ef412942298452087c1118ba5177e08cc5c74229845230ec63e823317cd08a610e8ba904522f3a106c93d126a159449d4159861a154405b820d02b2174c23d43198aca350c178431786320c5c18d8c6e863331a418c8c80864f11046764015802a1dca191c323064e0f5423e8396838715e421685b50be2348205ec20300cb066c12e8c2e80bf151c62e401580be1e0403280bd06ce070c060817306d61cec38e84d7088e00521b5c78100be019405e83670e7e017c032843f0f02070c0b980c109ae005439241c380be019405e81c286cf05b40e1c70d06ce1e8205ec0650f02017c1d281c3017a111c00a8522817b05dc05e41c3838610b43c085fd00ca017c3c884e306d60fd472b878a87eb0fd421c853287eb1aac66885fd08de215c0bb872686d701d400c836a874b1e04032805f02ee0fd41d2872487eb135c29140bd82f21bda00ac0150026125408c8d61194202f42c4420b8416215a05ec30d01790e962238e2b06d50e8e08c8c9a84171b6c178400b888e002a0e1c05f0f510196032805f0f021e440e187850f521e843d68799077e17f46b6856509a61aaa0e1c05f0f220c8c3c287a90f421eb41df85fd08e637543558cd119ba158c1fd81770e4901963c08065038611fc33385af028e017c3c8848906461e143d487b1068610c42f982ed1c0e15e437686ef0de21a9434384c70f160dc41dc83a3074a1d7c04d8307194206ac0888e850d3a158c1ee83f50f31070e03284970f02017c39f87a90f6217cc056878b02d21c946ec816d0e19) (ReplayFast.packedGroup 6 0x78c41a43d190b204e43e482c5063e196466c8e0710650f360b98e10877711fc21d841109410eb63f281690f910e9e23b8e7a873711fc36b84a0872f1f9c06187e485ef0bdc3da439585ca04e21c5caa5155e2aac556838988ee15942138d1a86f30de41e083bb15450e0e4fe8517140101f645c82bf146d003e007807c86fb15b43a64379954e0ee4560436d88ba0e6a1b1c57f04110d5e3d5879f0bf61dfa1a6c4310bfa17e457842098412177a1a4c3f5160d07fe0ff83fb0bf217cc43640a79526029c536433b963e2b142fd8b14816b02d449c41db90b6076c41e433382ce22ea136c49504d90cc65b98ca083ff210c42085eb107d07de0fb84fd03fd088619588c0823f260c4cc85fb1345007608f801d165617ec5994127824e0ab200ec5fd0441006e00e801b088a17e459b411f823e2b3a197cdd10eea377459b4325864a266c2fd89a4864b17e42fe899c805700ac01e432182722162134c42504d10c6622e845b061a35a42f043018fde237a0e4c1c91251026604c8ab685ef1f1c05687c083bf2a540ef8a1885531f6c0b98874853322d40b38836829311e434640d58532052406a8ad6853324e44ae82ed1259052617c830314d904ee29d8e7106560e7a071c0e31659045e0b4895481c70aa44f0408b8886123c7188651026e04ec0a481170115023e29d8b108117123c065809113de022c04780e3093611ac298829885d714c42dd42d995b203b449e42cf81da21ca158c8f1057a245a155ca6914de159453842a98a762c12150c399072e119c0e840f7843a03da14dc8e50a762322142cd4d07790a0e56a853b156d09f6554832b156d09be29d8bd084c703b441e4255860207620d0c1250616161c0d0424b8af60ae42ce42478d4a0d7211fc01501560c9211ec2e705de27e211dc32b161108be2b281a2844f12043b042218bf22cb210dc2f705da243210cc2b90c3d08561358866838f109c2b281c680b30b0c02c42138af607b20d1c2b91a7a3a12059c377016506860d181a084231f540f187e483db11dc0f6401f8ae2007a0f1c47703c5083e0748602841700cc1254035883a00d2083c43d020d07b62fc820a83cf11dc1d341e38bf2215a084c7610522042201dc30d007507862e481bf86e206fa01dc03b0a99077e10189e2837f0ee46b24107820e06fa026c28b0099076e2fd886483b3151c26685ce83af2844527819b131d074e0d58a17033626620e8c5250a7d07362448d8e8397072c132826b135d072e401825f1029013602682ac839324941958926809b107c280804c838f36dc1f840e99be617ec2f78b2e809f04741658587031a0c2c0d0816301d202ac00a804e83771b8431f82248363097c1338966834f069c132826b1359069e408825f1001068e14282b08343161c1858378833f103c208837d0bc106662a8801519bd065e6748d808327190c32f40fb8156073205ac9550bf6256a053c5fb153501ce05880b5002d013e715840d0c760b3c039811d1996041407d8349034e005c15480a7009d012618581250b0e124c1e88d770506058c2318469009232dc24e841e832301d470141858caa20aa0c1cb270bf62b220bfc2331a9e15d20becca90195059626284b70a7d01ee03d8c5105d6085c612414d808e193406f413f88ea114a09ec4db0079040e19089d513920f044e040eb81d6040a065c213019504be103876f011e0572065c0cb025e088c1a6412f973608645d54103982e31bc10c8c4281ef088461240eb81d6309c1088c5681d708540a640e9850607040b140e789761822068c1471946332c68f81548143028412a40cd8942129422086008197084c60e8c47042e2ef2061c4770b6217bc16285790631015e3c18057018605d40b3893681871e0c0b980568127324c2254085810a024c606821b173d024e1118219175d02165e58c27042e315a003c007096a26da03dc2eb0436088c605405b98a631542c78c4e80b3098c18f40578f06015c0bb81690fbd015e41d816b0fad012e576832b1641010e50185fb143d00ee2db85b919be340201ac4111a4a137c2d54031800626ec01a856313d60ce40188305007633743718693073e376402180ff009627741ab845301e2331c4d8404b8ae600d2021c56306723374371869313a6114c2b989de80770e7c1a78dd913d611b423b84791a521d2c4e585a3079900c622480310afe17fc1cf86d5094e0d3c22d847d0bbe15441ec40318062200c3f783ac806300c44b182d900761bec37e81011afe1f7201dcdff006a1fbc01d816d11f900ee2b189eb0ae605b4480847701fd00c60db8035089200ec0a7810303b606cc2d1813b026e00c4199804100fd00ee4ee803b1a2606aa01dc9eb08ee00d401cc56301fd00d601a896300720a6c15a80030086012c13c803a8087000c4f687f1079e000c1828cff00720e7c4f5844906721d3c4ee89d71a160f7421283430d4e241201dc7ef05ae0b841898c648073040466381aa806b0b640808d851afe00d437d86fd0fb900d608087ef02da35fc396872b020a3242019c2470edd007e16a8b6e803b2b5c56a85eb15a5006e2f98438800f0b1425a8884800b07dc0dc8962800300045a2800703de00045a2828d00022d14003829516b6007400d8b5116aa00145a483e1082a10245a685a903b2164c1498b4307d621644cb8073025a))))) (q (q (q (ReplayFast.packedGroup 6 0x3840a3847f02aa02bc1d88ac3065a2aa456b85e90c020c9c55b80c7140637242a0828f0121031e2da8254815f03840a3847f02aa037c147814708fe055441e877f0f020324063810b01fa02bc13a40e181be180422085e9046e33b43678ab7079e2b0c56a847915ae16c449c8a6d028a26f474183f90db20384564423781be24e411b8600828306ac0a08332846f037c41e8d79066507d61f48ada81a72ae414c8932819f1f5c4218841103221646828477060502460a3847f02aa26f4220848f05460a4c14b80910066328420b841d024a11ac2d4831109660bac1218245046e12ec14181f51a8e1462063c0c706bd032612c80cf01a62d8a063c0c9018e2e42121c1550546090c11b8c6886bf2d8c0628b6a8607333434642a382aa0a4c03d41c5838a379451d424190860c0c3eb41c5838a090212ccb8101922ed2126c0ed1271090e1498e6a8483379c48b41cd8af63542088c2b903cd03861ee81cc81bf037c12c81d50c020384447803713d2051c6bb82c501cb0da412081aa81c3037c12c81d50c02044419685e9049a33b41ea8a830646103c07080e505460d7c121846286bf0f54072832d028e0ea41f9844b1aad090e2d9825b04160d7c0b4895912a20b142b285c11c8a03c417282e91a56244c12185e686bf14d41cc836d02d218746ab8959051e0f6a151c32307aa1dc41f9817e849b037c12c81d50c0204442f4824d11c622bc23188c9028e35dc1d48e830356101437282b905ce34ea126c0df04b2180408885e9054609340a38d7707520da40d582b705ce0d7c29d8e830dca198c18f825f143a079c50a435f961a084c57f424d8bd2037c08882590c020a8c2a085cb065a117c29d8e83049a1b8c349816912b225141de89508547150454c8a8502fe0b1429d81471aee09340d581e7151d096608880df0bd217fc23f80cd079e0edc2208ced1af20fe4196825911ce223c14d88c111ae2324468814908ee0a8a12cc47f019a0f3c1db844119da0c141fc832d06be09644f6874f073e27741d789d684b311fc19683f9088233b406683b7079e0d7c0a38e5f0a820c14047842508ee171436c8cd907ca06ac66b8af504b22c421f2c2cd024a16041f2442596521e5c57f81490db2034466c812519ae06aa047c53b011e2b843c48aff15f20ebe219834307ba0ebc068812503550d7e1af8e5f0a8210940b4895d129625144a8894d091611e429d8e8307ba0dc412c869f0db110965428a8f14f62a2423c853b0aea0a8e195837108d90a7e0858154849b043c70682911cd1044606f811103aa0934457828783aa238c3008463028e35dc0d582b90af607b40ee88d6849b037c088860102e620bc43182c502d21f840a38d77035615ec0f681dd10b109064f489bb042627720bfca99010e24b2088c17f0bfe037c2f48e5f07f2110423f8d79019a351c1f383b708a6239c46b88af111e1f1446088d109160f74176826b084a0d0c05088990756051c18381ab0dba15f437686f30d32198c088831f02ba10ec15982b505460a7c1268241110630d414381f488a711fc06683b71cbe0eac0a3817310ce2164423882f10aa0f7421482ed06860ebc0d58125060e057427b880e84b30d3c1958407171604c4240417f8bfe037c2f4817e8443213c13589ce82ff397c1fc847f1af203341db845311ae232444787c50aea05fc37188d10cfe385c110825888a735e41fc847f0756051c244834f1c2e0e7c1e6ce5f079a15d436c8cd908a605cc433885505da173c66b880f060e06aa244c54108fe101c1e68495091205cc09888590ffe0cac29d8b8a892b05cc423448982e621643ff832b0a762e2c240cc8502560a3c600446d9a9e0e321adc67b19a20d6a209c41310fe05b43e5441382d2104a231c87b010e238a22fcb11129617fc22ec08716190b7e16f82f3056e331222bc10d10b1114e4578173105d0eae1d5845310f50eae0b4816d0f8907660c380ca81bf037c6bc81d481bf11540a388e508fe0eac2f48b33153617fc59b82ed0b6a05cc432832d07620c9c5798b1b161e05540ec8a1f060e372405481ab01be0adc11b854113d60a4c147807a88ab23940b4895a88a705a40b987e0879b05cc42743ab879a162c2f48601088a0cb423f849711ca2c3c2298af3086a051c6a983b106d206ac58d8b270af6044c244834307ba0eaa229c95b015a2c3a1e6c59b0b160f340a38d47088a0f541d483231aae0fcc072844b84e60a3c28a444591ca05cc43243cd8bd20f3421cc0ed12b510c62188aae882b080c20a4431877a333c36f8a73074d1056029826116f10b6607682d9126224d449985b10829107e5348aff157e0f4e7418d4f04650a66056829886070c0c41443af891615f433882de8397072c42c88350c6a209c0f642859166231444988dd050a3a0a0e5c85907a620d40e581ed060e209a1b4c47f1ae107f645888c311b623341d78e0683f30b943e4883307a20b142da826704be0da43fa88130a0609340fc81fc882b0a141d343fb8b620fec1768e0702721bac4808aff19a215d2209c1730fcd102e1fd82ed027205cc43b43fb90e2030c49443f588f22bfa1e6c3cd07590fce23f80d108221b3a1f8c20304690fae42088590b621ba466683a687d324fc0568abc87cb063406843e382d2257a1edc2c500f50f4e17287cb10b20b1418f865b19a2) (ReplayFast.packedGroup 6 0x3600680dd01b205546508293082e05f2006c3b1002a051c23f86cf073610440de808d017e0342004cd57001a119c0048400807f004c1d880151946051c196809107aa355c1cd83f301020a3c06b8380807b10dc0878a83079500c62ff8b36804b09644744013804a004c00183aa805f118c472402b82d21f82012c02b0026354c0d5847f0122000c0078d47069e17fc2f48527073e0884135803f004a14ec08888588057004c6a981ab000617fc2f48527004a00ac417886310b20b9c731822e805700ac0b98286805705cc457402580061112011cd7d1ac20f6401180b705a20c42011c11907b2355405880f88027024430080130fe21fbc6898101005e19cc1708313002a010401183d9069e01e403883650141008e30080130fde00bc00a8d1306260b84080808902c9004e0098005012217a4209847f001e0d3c6a38e17073e219c0b988b3119e0f4c46940138c02001443680130fde05b44b04013800a21b40b988e4800b172c018830508fe024430080cd01ba0f542a0801300d2040416b8e23096e12fc0c481870322022c0024013802600c42e5847f019a0f3c1ea80250a82024406e860107f20cb42f48023062600ac03582c7007a0a34041406b8356252c43d8945129a25442be811304d1008e00980310b9611fc06683cf07aa00942a0809101b2037430083f908820c1419685e90b020b340ca802b00de0c5401182c7007b16c4065820102d20a6c05786d90c9e22bc0a282e28047172c6de89050b020b340ca854101960914124806b02a20a2414b82ad026606dc047831b007a008a047c541007a090a035c15500d6324c25884b90a3206e447c406f8a8201bc163808382d20a6c18b406f920a0c5c01ec53b129500ae0098454804b172c06a400d9aae119c1eb800d0801004e0a3803108fe024403780130b9603340aa80c901b232840928289065a328c04081b7083a106c20b802d01ba0c9c22083b1002a0304247854106220fe41478293052e36f41bd85a904da07a428780830a5a00f4047802b063632145f68c89187e30945e38025027900ae18d89eb0056308409d89ce8057135404b8bc917862e440158ba6811f1504047802313d602e46018c1318320a7409d89b08173135404b8b8f177e2ee40158ba4811f2f7c60a8bb5074a31a201ec147006211fc04880130b9603340aa8293051e0364650812501920c441938541007a0c6c12180f7043e2e7201ec1470062024403780130b9611fc06680d91942105c1d8848f065a328c0aa8081052e1074220828f0b52143c296802d0836005406e812501920c446de826d010607a414983f9064e15040db80c10172039c0478023977a30745f38c7d18fe30ec01184d90079023e00a808f0535039e048803100de172c23f80cd01b2328409288e5056e06aa05cc15505260a3c1218c15012e2ed2037c7f101b235f201fc26b10c500c62e58141029200fc017c09108fe110c3008e1719de0c4c17083e70ce6040409a82d70a82106c20e804102aa119c0a58195005e00c413a80b9076a0d2c07381af000900be04289ef00de09e40174195852a0652017c07f045a00bc5db8c6f0446305a0cac1ef0b5100fe0a0810102821fc4048803f07b20d94033807100f20d3c00a85cb0c02052466382e106260286221867305ae15041cf8279083a38fc05085a8807f050408081490b960504044803f062a00540b2c601198e351c221847f012209d433983f905ae1074020868f02ca119c0a5839d040e048c0da81950f4e324400f83b2832b00bc037819519c200120b2c47f02a902266a38601088611fc04886731a260fe416b841d06261a3c30086730082040400a815508ce052c044839d0726073c13c81650e51073e00a855304ae09443948df0829305042e587ef0c0105061d5844508fe024400785cb0c02385c6a3834f0bd20fe41cf8141053602bc371867f0f8a232411988d082830d3c1cf847f1c2e351c2e583cc807f0be410d40138b961802007c147001e004c6ba401186aa03440aa828f0319003e0a38d75001e0024008803f066103ae1b08542815f16c42ba80ae81bf11fc1ea847715a20fb407883291961032638580d90775028614a80ea812317a406f8091014203242ff800315a603b412a8d5312710326050832d01be2aa423f80910c0211040668ced076e0f3c55b8ac306e22adc6bc83f9137a150445d8ac90506073c0788e60818f11e435781cf199e114436f85c4815f1a3423b8afe8143037c41e80df137a024415980af018e028455b88bb012a26f41418541019102be06f89bd014217a424b828315aa20f455b8939015a2b4c2ff8ad70b62052436c8cd919aa0502050c0af0bfe037c2f4847f019a0edc22083e71a8e0fe46bc828515aa20f445d8a6d15ae2b245548ac314e60f742148343053206ac31a830705ca02845014299891613a2142cd791c7102be30082851aa60754057428583aa037c142809104ab095445d428581be2b4a12cc87d015a23320e8c1d10739095615f81aa846f23ac14288ce819304c45b240c7888635ea048c0df0bd202442ff80c715aa2b4c0768939028e354c0d5857b01920da456440e1859e22f2063c0910bfe037c2f480c71aa62b5456981ab0af603242938ac8819311dc2b282f10d9a334466e8a6c818f024400180af81be38e2048c0df14da)) (q (ReplayFast.packedGroup 6 0xf3c00a847f1a62104421d830d025e00c43a580d0801f000c23f8d310822001436a8d5f029e003465c8aff005e012441b8aa1116a26f453389331572014c40d800f08760c340978565146627f415f820316f60a445be404988fe34c421084110daa053c65c8aff0552206c21d830d05ca01040b988cb111222742b285f904d6068a020c7fb10a2207440585650bf200f612f81a2805f2aec4298173119900b62bd8012800b000c6698004804711e42e3838c80370254137401186e20ee42904005802200140068003029e006c0118ad3005725640b484628047000c0a7895f11d205a456c401b88fe053c24783411b56051c1db8411086e10fc127843b194200cc00d802300621d4c0684023828e101c42881ff0f8e200442c800f109214ec19580c702562e3200dc869006227aa008c0110006006c65c8003029e003424b8023065a32bc076895d07f60232011c003029e00140068497005607fc01e82f6803700440028003029e006c1d6802a8037006c21c4011800632e401180050006123c23f8dab028e093c2078411002236ac208843b05ca053c42c802b03fe04e401787ca8047008c00d8005001a000c247847f1b56051c4f58411084210fc127843b194200cc018802d10d900c66d5841119420d0423f80db0a820764068402d85ca210400783d104b607e2011c003029d0016001814f00462b4c01188bb0036000c65c80c1004600c40018d5f000a2b742188acc800b008c56480031abe03040118031001a11d40168aad071604b4002402d937a02540164031801a000c24b8b1114ce00c42da8dab028e104421b815f15fe0b9435f86eb19a20e9c55d402d80a60cac5b38d631799008e011802582e6238a011c17308fe0034001802d1972128c011823711d9008e001847f1a62104465c816d0046102c21d82e50272235a011c47f000632e4251802d001a125c012814703f90036001847d1a52000c6a0800d004620f2015c83f108607fc015824119720faa015cdab028e104421b815f05ca0faa011c47d0006357400687c5001a00ac011800d000636ac21b8859068201242228863058a20bc10981aa807b21640b483970fc5008e0068022805f0b140e54023800636ac21b885910ce218c0618864801b003445d8023001a000c66988e50bf2238a011c00319a6008c0068003005e05b443d402f868236ac02484370356239447188af0e8e235a016c02d11d617e4476402d8be617bc4744023801a05b4001887b1b56051c20884370882057c47288e711ae0e5447140138aca11dc2f182f0801b00340b98e36801b000c24f8dab028e004c207841102ba057c006830d041609d40b98aa914da280c20a89bc801b000c6d58411028e057c220843705ca006c0b98ad315ae2b2456a803d07bd00162f581c680070244002802d0046003445d87f101ba014403480030886040433982d7137a150420e81950115008e0068005005e00b4020802303661802011c0410fe2110c016800508fe02442f4848f00a2018c0118cef038a0c4c080867305ae26f42a0841d032a0a0c613815517960214067814b018a08741038bef047231ba011c3d9028e02ec127802280c70244002802d00821fc4028807900e211fc70b83650fde0054033834f1a26040418981c5014101460ea8040807f00fc4994041801a001445d402d801a001423f85e9005a376467683230e2e104422080d101c100b60068005005a00be00188ba805b00b40ab8005001a180422083e7002a22ec6898101011207141898164805b00340028091005e000c016402f802621ca016c0050122180449c87ef002500362f48005005a01442ff800d092e0262006c005127201440168541000a26f4020847f0122123c0a380c90752175c006402d80a217fc02080050bd200b40768ad2805b01041ea832d150602441918009005a10041ba846508fe02cc1448ced0822103c20480510bfe00bc002848f01fa0a3c14982970106024c03784b707e6018c49d82b10101014630083f9008200bc23f80cd079e0244035832d000a01442f4808f137a29cc14185c50dc619dc55b8ac915522b0c214827d05e902360fa82d9127501ae020847f07aa0332020c041012201ac0878dfd01d60d9a035c0051c6a00bc002806b0bfe29cc2f48041137a0a0c04785c502520244046883c811f11dc1fa408d937a1b8c33f847f12722adc00782331c2e2b0a035c5e9000a0104048802f0c0201ac0b389bd025211fc0468935083e385c007408d850604a456989391aa606ac12a81e6808301040b3806b800a20f2020c005012204a40098938807f083449a813f126100f60968388806304a4069402f800a2b52009c47f1a8e003a002c03100260014048802f0bfe0c1447387af0202388a017c1d5006200bc01f888e8063004c196800508fe02440b480310bfe11040668ced079e03641db895d07f2051c6508155083a03c414782970b52140c57a8b1d1622100c5944031808200c40b48013000a024401e806a81070cfc15040818a3614746278c87178a308c2b28217120101be0c68de3024d01ae1968959128a24b44a8843500d500f6196847f007901ae2b281e30dc61a4c1de80df08bd010601886011aa6051c094803f000e0392018c005006205a409489eb12b600fe300801308fe02442478147019200fc1d485d70a82) (ReplayFast.packedGroup 6 0x1ca43e64009800a10b4239801b004a004415380ed11e2002c37186df0d621a4c3528499076e002448b8d450ac633fc10640098e66040467782cb1a32111c09b8009007d0046002801b004a0044006c101085a11cc016802f02de002c48b8935001a1b7c67f8e210d4a158c6a288f0805f040442c87030e0a120c21e8cff00460a4408d81370cca1732016c101085a15940168923122e00342d9857b1c420ac413f402d8aca0f74080842d08e6121c0b7882910321c0c38285b319ba05142bd811504fe141437186a10d3a0acc15e86b10d2604dc3f5849907da01e4394835106fe2a82008c005085a006c012800319de34640228447001a05bc008856510b10036239800b0fae0034498401188e605bc404882905fe33740a28184801f1ab435286ab19a2159441c8e851229002e4918e8319ba003c4994005803600940018005023210ec65081010042354c172809b0016008c00882a71a7239fc29b86b9005a28ac1178a8c8023000c008882d14562a341358427045d008e2418108802300440018a1310b229543c9879504be080c15c802b1c122bfc32c864100a6066c3948992802316cc00184270aca11dc73d86df0dca1a943318e85103e1d944fa876304d63824101853700561ca4524400b82320404001877b0efa29ac0088a3700160a9c69c818b0c1a26045538ab5158e0af4729400b800628041018147020220ec130802b0045001600d8025000604040058005010e24ac48882e9005e0a9c47b80590cb2196c3278cd110563a0c0a18d57129100be0018005010e24ac488820304be1ce439d81010fbe00ac238805503c601440174055800624ac17487390e761b9433180590e5223da002c003126e280453580ed028a0bfc2d9883b105600143278a370db234641d38ac68017000c00d80250016021c39d87391256015415388f70586099c022891d05ce15ec18f81ed0cb6253c66889851d06252202ac003004a006c005808712561ce439d81010fbe011448e82b905ce15ec70481ed0cb6253c668848319fe042474182910236252409b872914f2041c03f404582023162005c10100061dec3be8937015a03b455a800b146e01145638051887a33fc53c810705221ca43d340458af6000c535877d0ef6004c15e87291301002e00180ad156a1214076800b107500be38f894e8017000c0568ab514d616cc0088101170e161c08e82cb0612069466182af08c2260414581a919fe2b1c213847706de39ec1db86e30dbe19dc3528055154e002c1e38045193d006e012801b005e051c0288473085a015c6a98063043205dc44b889b04be0bbc0d1831f0ac6159433088ab0d62043c65984991aae229c1e088a880c700bc012801b00a2015c6a9814702ee018c0ee814711ae16cc2b28e01002603c42bd8d57112a227417486b280c705dc2d9814705720c6c44a820300c6077444f4063885a11cc2b28e011cf603c437186e11aae1ac4349863f113a1264248853b070e089202bc051005e051c00d802507520c340ac80151aa6015c0bb81790f75015e0bb81790dea1ee415c857b0026115a028c02f028e006c012800300a2354c02b88ad13f228ac21a825f047a068c2b281dd1519015e0018d53091a051c0ee802d800600b4174825f063e196c66881e3164100b60018a13005a27d2029ca1310b2099417483f080a300bc00d800307520144456817310590146017830d0036000c6a9848d028e056400a83a900a205cc38d88a1021a15ec0f688d480a31c1c40f810d0af607b442c402f805e006c024c17708c500c60878d56805f006c001808712a9006e0128003003600c401781471aa601246ab80f1021e0a3c0298607006e0142029c8a5144a29a42bd82bf0dcd01462d98e0113fe22dc51a8203057e3152024c02f1aa6051c01880250006181c2a08283006e316c02488a5144a0afc0f38c8b14d20a3c36140498406280a01bccf3025e1074104402f805e00941264017853e005a018c02f004a0ea4126402f803622ec0ba883c803700940018a6b005e03b400d8936805f000c535802500ae006e0a38d53146e01f42bd8013003500ae29d8e83012a06ea012c0030039008e6ab8ab48037077456340118ac6159467f8ac6801f158c113820c800b0bec0a2809d000a20aa006c6e3078a35ca002c62102b5000e001800f003600144de8cd3006e371c00a8dab082211fc3a780d0800b000c669801115a60044001800d000a0094669814f00560f8c47240118006003400280251b8e371465c849700462b5449c8a6d15862b2455480110159008e001800d000a00941a083b71b8e37146698cb9029e115429d808702fe25444a28023129900966e380151b561044017812f0061006e00d87ff137a11fc001814f000a009436a8458804b27ac0a7858b1972012200dc00f003620f4007801b08fe001436a8ad300060d041db8d5f1972025400d80510a762b247288aa88037014429d800d0a8211fc001814f000a006c65c83411abe1b5442c83b710c617e42b28c8d0522322c07a82c50f7d006e028800d0a82000c002801b08fe1b540a78024803717e400d405195aa000c0a7844480931e3419c881b000e05cc4458887005a2212011c565065616cc1b88022805f0c3418c819f1a61003e002800d08fe1b540078b0f08ba2ada007c003000a0034007894b0682))) (q (q (ReplayFast.packedGroup 6 0x39e200cc0050006002c007801908e610b400d801d11fe008466e86df0d4a3a1402288fc8043158c2b28cff12010076002800f02e2006200dc005001e006404385088033021c008c0031205003e00289bc80170ce4002c003000a002456c8a9f0016003c1d48a2304be080c0128011054e0464097803c8023000c598817711d1003e004800500062cc456c817112bd002e004800500062cc456c817910d10026002800f0012002c00c80110bfa040415380ed12b604640278d7d1ac2051c69c8e4b12de026c1728d57003a0c7c00d865d145e25ec1238a7e803b099c12f8968803725bc2fe842d063e196432e86610c821a0435286b10036007410182350336075c72b8990803b25a41ae8a0a8037291452981bf149d004600c800b0012003c00280030f461e9450d82a704be2a5c4ce82e90406004408c804f1afa062c35e8e4b14ba026c5848af1162e066c11a8231037d00660058009001e00141e480190bfa10e200cc3c9000600464ab801d01d9002e007800b02ee0014472400b8022003c002800311c2286c21a82c504be2a5c174820302d2255c6a98a5d004a0c7c0d186590cba158c32586a5039a092c0cd8503133a181c01b800b00b50046004800f000a00441d485fd01da05dc43e40118012003c00283a90021002600780050006006c0108cab003217f42cc8119025e05e441988130406002200cc005001e0084655801b00061e8c3d2885f1436040454b82e9040605b44ab8119028e35f40978d530046026c52e82b900320c7c32c86410c9e1a0411a82dd033609ec4ce80ef0e520414710807316122bc40df8b168033000c5918a5d14362a5c10181010f4a1e8c2f4802b05a60414710801918822bc40f9805b1b161ca411d8c4c8043006c0108027000a16640074027800a003c00d800310be00840b689568037003c002801b004e05e43e44027803605dc007401b800a003c00188e102e6217a008c00311c205a44ab400f800a2b52005c28f18962fe40f8812b16fd0026303802c800b000c002801b0052051c0088101023235f4011809b00122a5454885fb02f220c469c8d571c9629f45438a8b078214ec0df832b06b61a0a004c01b002235841728d7d0136008408c812f0202354c0a38029000a000c0048ca3054e34e46ab8e4b035a003c01381b1134200bc101803f056a066c005831e807f290c2158a4c807b181c1398c4a805f283c2158a08804f296c0ef8a19133609cc032400f8bf6147c192834d06920cec52d81df033601941dc80db1865002600d8011004204640978d7d0202354c0a38029000a000c0d38027001205e441188110406003c71e88490856355c42840098202051c001885d0012355c583402d84ea312a013c021034e04640978d7d0202354c2fd851f14b6077c01581b705a6006418e8c4117ee07940f981eb1862313c605819d09a2009a008c029000a00440bb88e2801f003c4d0402b801e1dda00dc029000a006c0b8895880530014569401b800a00460018b2a8017064c11a400980062a5401583d303be056458a4005804a006c002842d0012046421d80230202051c0108d5305ca002c1538d391c96355c008802915fe00b451489f712ea29dc2868058805b10ac7418ae51cb21b8a014c42d0aca00a401685bf066e1b8c72c8a74805b289c4b98267034500a62b2842d08e6078c37186df0d621a9424c8e85005210ac72b8a3e805328f41df8a46802300442b282ab005a2a92008c4730006004466e866a802310b437186df0d621a9424c897f06f23514519400b8012006c08c843b05ca354c0108023000a10b4012800b02f221642b28011102e00f440340118aca10b423981e30dc61b7c37281790d621a9433184991d0a1c0440286ff00b21fa471e87290da60102005c1190042051c0808023001627fc0178a69040609840158d5715fd003e023827100c9002e6a98147020210b4239856500161b8c36f86b10d4a12640078829144a0f146a28a651c4225c2007c119194204040a3802100161b8c3498ad1085a11cc2b283ed00521ac424c86d90c9e10ec019800f1c7a18da007c11908760b940a3810104e2355c0ab81290006003c1c1820305ba03cc30c862302f60f141e18aa0801f1594080844719920a4414685411821002e2b2847319ba113429d8d5714cd0026002842d08e6006c01281010012021c0058011001e00fc2d980530b86158c67f895080a70a9c23d81010dbe1b94352866300a233fc2b182911d0a0ff46c888ef0a0e2462028c91b11ea0b9c256403f8e621cbc19a8928801f021c21684730aca003c24c83b7007e1b7c3528e85035500fe41c85bf089a249c29a836d1aad004600d800b054e00240438101000a00940018cef0b0e048408e82cb1a3206342068447026e01840348045002224a439b894319fa00b62158afe802301a40308087085a11cc2b280110dc61ac4349849907da00fc67e802d039100fe6e78c2b0e6900b621684730dc61ac424c83b70dca198c0348061010e343467e80a5005a10ac72b8940805b243c47982e900b1004641c85bf0e6233f4493400b8012021c002801b004a000c00581790faa027c2d982b90af6004c13f8a310501002e0048087000a006c012800319de161c08e82cb1a3201140c684470a4605e414087d50fa21f6410882e908561b943ed866300b2) (ReplayFast.packedGroup 6 0x51c0018ad715a615f41c282bf00262adc0188ac880030004001800b16590006000800b00062a4a000c0050afe002c0008003000e00241fc88df0f4225543cf844905ae0404007899902da19cc6bc8dff10b6046c03480750d1e06ac67e82b501c61504582804b1909003e00188df054e05b442d4009800e002c0008003022d001e002800b00060c0400580010006001c00785e9067200240c7817310b60ea46518273142e074c01b81ad040630ba007c007028e00141fc85b30016000400189e1164226640c78d5308ee0b040d582e7063e196c66885c501c605cc42d83a91946355c13981d3035a0072003c147000a002c000800305aa05cc00785e906ae0ce40ed831d000e1e841d48a17006e080c00c82971aae038c2a08c50803317a462985a50b7a143c62884af032d003e6a9800102e600141fc857f0016124c00187a10f3e278459081ab10b610a423b82e7056e0ea4740831f0cb6003c64b801f01c5003e2d980030cb2196c3278cd10b8a113c23b882b1425001e16a85711b5d00160058007000600144f1400b801e002c000801582e2256a007c00b0002003c0b8892c802309ac1338979115e0a9c417400f800217ec005800f02ee05c40bc890510f60b5c08086731af2046c39f873d0fc23644034894519fa10ac4a5400b801e1fbc000800b02ee2392005c00f0fde15fc00084930bf605dc0bc8d53035622bc44787c50752328c2028899002209cc0d688830016066c67985f51cb6082c00a40118fde22bc2d983f911ae108c44787250e4211cc16a80110d5635b41db801911821b142898077052a06041a381fa803311cc6eb842b11a200644644011992e334400f829b0b89003e0008007000a0ce400789eb08e60b6c19e8d7d013604643a987551c96062c00d89d913a207844e3400f80020014003838e80030004007811d137a19cc002400f80062b3c56a80010202003c2bf82d70022000c33980290bd20d5c6ed874d006a1e04012830f0042009a014c673023635e44de810105ae24e40b7877f0f0229b441e8d9100d233f4554842b156d009e6958d80804b15c42d08352804315fc2ee837d0331004600087ef001d002e44181ab017a2262000c003159e22ec0008d53001500260d08391038213fa000c003159e22ec0058001000600440ba80a7023e28e42f48157137a076c0048ca3008609cc01b81ad017900460088ad4802b08a46014011835629b400a8983137a05d40088273140600dc726401588e610bc4de8021002a3a0c37181750d62004441e84991cae09cc1db8dd31585005655b8147090a05d40088273004e00543bf883d00da009420c402786e60d142ea85dd04a500960518b7301a100860a38157137a260c55482bb085605d455b8009107a280c1398d57029a066c12e801d851e30da000c003159e22ec0058d530001002e0b589388003000c5678001003a000c0534001803a000c00088bb02d602d2000c8bb003a002c0018021052e0a541ab85e905aa32f40c185710ada158c0a383390afe1e0401d8043040600042d58411004a33cc0fb8275054a32846ab807b01ae0a0c730402585aa15fc2d584110076065c6c083630246116c06580d104e900063c084930a06143c28984cb19d2065c554854b0a5e2b0c000805d004a2ada010c5e905aa32f42d28d2d040a34940c1850f0a2210240104025890a0fdc360402180060d5c2f484930f022aa401d81970a8a051c0ba883d1c962b0c2ab822b0a56121455b400b8016007600e8003159d0076536801d15a9007e6518147090a355c07880fd01a20fbc00b8411082e0ca41bb801f03a1007645d89bd000a11cc1fc82d5085e00742b1829719ba1b8c358869302d6126421789bd159224e436583ed028e04b46ab82830a822adc1c38bc6803b10bc23983f90afe0b544de86c515922aa40b5842b12722adc0a3801d093218dc2948d5702160d6200ec9bd155210ac55b848502d624e40a3877f0f0210bc2d984730d56325c66885c50a6a05d441e8ca31aae03c407e83ef002e0ca46ce40199c96106c07d4011875220f2004c83d075224e2003c4930006162c0048019000e007419c8021002200942c382cb023a26ac4f58e7f12c626e416182e9063e196c66881e313b60f8421e804d19fd009600880210b16002400e8339000e00640018537135627ac4d98e7f12c608f42bd831f033626e40f686590cba276c32586a519fe0ffc26440118042162c004801d000e000c01282a70ffa05b4008830b1ac10096169800313d626cc15381010af60ae44dc87fd03da05b44ed8011087a3322010c58b001200740038003004222340b48d530021008600e8003000e12342c58009111a27ac4d9857b137207b40b489db0a4e0042003c0190b1600244de833913d6021c2398179000e009447f88fb0f9e008417482a719ba258c372866300b1009619c8d530232008c01287f70ff21d1c42c40258232008c6b082e51afa051c0808473067210b400182a70036355c05589630206126435586b519a2198c02c89a703c626a2003c177010e162c43788871aa6001c442857b03da0e8200dcd39051e0e8a00cc58b0012006c00c89ea8037162c0048025061a000c00d80a91ac21e1c4464025803a0c342c58009000605dc0bc801b015235843db401d8b1600244de401b861a05840b18469083a)) (q (ReplayFast.packedGroup 5 0xc0a38605041e2b3c54989e111be001c59580c31c0e2c84375810f19a2355c7418b04800f001c00183f9164211dc4f08acf02e60c1c42d81ab06aa0b7c07f818f0ac60b54692400780062b3c74082df0356049416689e11526285c1018e8102e63284097885b18aa312c09880d716fd00160038005002a2b52003c001000a2cdc0018001041e001456a87ad0f562a6c2da82ed02ee239408c87ef1666008c2bc842d164e11bc0bc86a910ca006c725818b15cd00160008005000e003408e8101059604842f68dff19de34643288137088e063400480d5001605c44ac813912a1002e49c8ad302de098a004c11d08e6358418382e50012003c0bc800a801f29b45698a030c6e070a006c001000a001c0018605002600340248e48801b00440008005000e000c3028013024217b40928307025e00340bb8721111e2264202800f04060b2401e400d800a0c1c09281470022000400380030c0a004c09085ed0efe2b4c0068385051e355c55b40138bda004c724817102ee21ea009c011059a16040908125060e06340074011915e05dc536400f825e00340bb8179111e22643e282031c96156402f88d0801b04bc0a38781117626f45018175040620f462a8ccb194604b400b815317f10026665823f1a19001e002800115ae001c0bb8dff11cd001e0008ad70006083c54e89ed000a2cd4043895d000e05dc4738d7d1ac20c1c0198a2102f2080c43382a70079001e10a825f04ee2882002c4730002000c00280e90c0a001c00485b1035605dc66b80ff05e61bcc2b18663137622bc008831f05720dac54c4009800e000454e400780060004002860501d211cc0038171035605dc69a80ff0dd6158c66887bd001200341b5887a801b000c00086050fde051c447829b02f21f141aa8d57051e3492004c1ab1a6a1bcc331847301fe158c0bb82ed02e205e4004895910f624143f082b9027233fc1538050801306ac0bc84731a6a1bac66887bd01fe158c0bb82ed028e002408c8cff06aa002e190886280130bb4471888f053604e401888d6800f001c0bb88e70fde05c44ae40078b6606ac59a8e4f02ee0ae40f688e704fe28c4594400594da0014239800100061814107800715ae24e40d5816b1a0a22ec375836b19a21a12003c0030002083c302800508e61fbc0a389bd15ae06ac45d8d3502ea1bac41e8cd106aa32fc3468411083a158c14185a7051e355a002c0050002000c19789bd15a624e40b580ed001a22ea002ca6d0002000c19780050356001c56b88bb15a618542be81190026008c56440078b6611cc56b88bb15a60bf42be82a71c7a10b431b86a8800b0004001832f0356) (q (ReplayFast.packedGroup 1 0x25545678009010e2caa004c00307f22c8423b816911be37fc1b580390355001e0028003000e046456787ef1ac2008c59582e502722c82003c0050002) (ReplayFast.packedGroup 0 0xc0028b2d0002000c0028b2f000a000400180070c0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19170 : (runProg 6 (evenMask 217) (s19170,get4 s19170 0) p19170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h90 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4810 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z5546 u96 96),Z1042,Z1042⟩,⟨(R u43 Z2216 43),Z7274,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨Z191,Z4946,Z191,Z191⟩,⟨(R u90 Z1283 90),(R Z5726 u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2360 109),Z7744,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3680⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5216 u86 86),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1587,(R Z5826 u126 126),Z1587,Z1587⟩,(R u113 Z2617 113),Z4004⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5377 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1949,Z6819,Z1949,Z1949⟩,(R u107 Z3035 107),(R (R (R Z4576 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4845 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,(R (R Z5583 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2242,Z7446,Z2242,Z2242⟩,Z3462⟩,⟨⟨Z310,Z4997,Z310,Z310⟩,⟨Z1365,(R Z5753 u96 96),Z1365,Z1365⟩,(R Z2483 u80 80),Z3735⟩,⟨⟨(R u107 Z554 107),Z5257,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5853 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2694 49),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z959,(R (R Z5412 u56 56) u120 120),Z959,Z959⟩,⟨Z1996,(R Z6939 u70 70),Z1996,Z1996⟩,Z3089,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4866 u96 96) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,(R (R Z5676 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u107 Z2274 107),Z7568,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3536⟩,⟨⟨Z353,(R (R Z5025 u56 56) u120 120),Z353,Z353⟩,⟨Z1430,(R Z5769 u96 96),Z1430,Z1430⟩,(R u113 Z2515 113),Z3825⟩,⟨⟨(R Z617 u80 80),Z5278,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),Z4242⟩,⟨⟨Z994,(R Z5474 u86 86),Z994,Z994⟩,⟨Z2060,(R Z6980 u70 70),Z2060,Z2060⟩,(R Z3180 u30 30),Z4743⟩⟩,⟨⟨⟨Z172,Z4897,Z172,Z172⟩,⟨Z1204,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1204,Z1204⟩,⟨(R u109 Z2323 109),Z7638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3618⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z5049 u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1489 u30 30),(R (R Z5792 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2551 113),Z3877⟩,⟨⟨(R Z774 u80 80),(R Z5312 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1876,(R Z6719 u70 70),Z1876,Z1876⟩,(R u113 Z2937 113),(R Z4474 u96 96)⟩,⟨⟨Z1018,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7110,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3260,(R (R Z4780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4816 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1090 u86 86) u93 93),Z5556,(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨(R u107 Z2226 107),Z7411,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3317⟩,⟨⟨(R u65 Z231 65),(R Z4958 u86 86),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R (R Z5734 u56 56) u93 93) u120 120),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7763,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3688⟩,⟨⟨(R u90 Z501 90),(R Z5221 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1616,(R Z5830 u126 126),Z1616,Z1616⟩,(R Z2650 u56 56),Z4032⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5391,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1961,Z6862,Z1961,Z1961⟩,Z3047,(R (R Z4634 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4849 u93 93) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R Z5657 u93 93),Z1155,Z1155⟩,⟨(R u43 Z2246 43),Z7467,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3489⟩,⟨⟨Z334,(R Z5004 u93 93),Z334,Z334⟩,⟨Z1397,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1397,Z1397⟩,(R u49 Z2493 49),Z3758⟩,⟨⟨Z565,(R Z5262 u93 93),Z565,Z565⟩,⟨Z1731,(R (R Z5859 u56 56) u120 120),Z1731,Z1731⟩,(R u113 Z2714 113),Z4190⟩,⟨⟨Z980,(R Z5425 u86 86),Z980,Z980⟩,⟨Z2029,(R Z6955 u70 70),Z2029,Z2029⟩,Z3102,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,Z5682,Z1189,Z1189⟩,⟨(R u107 Z2278 107),Z7576,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3553⟩,⟨⟨(R u16 Z364 16),(R (R Z5032 u56 56) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u90 Z1441 90),(R (R (R Z5775 u56 56) u96 96) u120 120),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u113 Z2519 113),Z3854⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5287,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1819 107),Z6402,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2813,(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z999,(R Z5481 u86 86),Z999,Z999⟩,⟨Z2077,(R Z6998 u70 70),Z2077,Z2077⟩,(R Z3184 u30 30),(R Z4749 u126 126)⟩⟩,⟨⟨⟨Z178,(R Z4901 u126 126),Z178,Z178⟩,⟨Z1213,(R (R Z5711 u93 93) u96 96),Z1213,Z1213⟩,⟨(R u109 Z2327 109),Z7648,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3635⟩,⟨⟨(R u1 Z420 1),(R Z5054 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1574,Z5802,Z1574,Z1574⟩,(R u113 Z2556 113),Z3881⟩,⟨⟨(R u16 Z783 16),(R Z5338 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1885,Z6736,Z1885,Z1885⟩,(R Z2970 u26 26),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z1025,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1025,Z1025⟩,⟨Z2169,Z7115,Z2169,Z2169⟩,Z3264,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R Z5564 u126 126),Z1096,Z1096⟩,⟨(R u107 Z2230 107),Z7421,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3352⟩,⟨⟨(R u65 Z239 65),(R Z4963 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z5740 u93 93),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3712⟩,⟨⟨Z512,Z5230,Z512,Z512⟩,⟨(R (R Z1620 u93 93) u96 96),(R (R Z5834 u56 56) u120 120),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,Z2669,Z4040⟩,⟨⟨(R Z904 u26 26),(R Z5401 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1967,(R Z6891 u70 70),Z1967,Z1967⟩,Z3065,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4856 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,(R Z5662 u93 93),Z1166,Z1166⟩,⟨(R u43 Z2250 43),Z7491,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3496⟩,⟨⟨Z341,(R (R Z5010 u93 93) u126 126),Z341,Z341⟩,⟨Z1412,(R Z5761 u96 96),Z1412,Z1412⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R u16 Z582 16),(R Z5268 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1756,(R Z5866 u126 126),Z1756,Z1756⟩,(R u113 Z2725 113),(R Z4212 u93 93)⟩,⟨⟨Z985,(R Z5446 u86 86),Z985,Z985⟩,⟨Z2044,(R Z6967 u70 70),Z2044,Z2044⟩,(R u45 Z3108 45),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4880,Z141,Z141⟩,⟨Z1195,(R (R Z5689 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u45 Z2309 45),Z7593,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3591⟩,⟨⟨Z369,(R (R Z5038 u56 56) u120 120),Z369,Z369⟩,⟨Z1449,(R (R Z5781 u96 96) u126 126),Z1449,Z1449⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z5299 u56 56) u120 120),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1843,Z6422,Z1843,Z1843⟩,Z2833,(R (R (R Z4356 u56 56) u86 86) u120 120)⟩,⟨⟨Z1003,(R Z5485 u86 86),Z1003,Z1003⟩,⟨Z2086,(R Z7033 u70 70),Z2086,Z2086⟩,Z3237,Z4770⟩⟩,⟨⟨⟨Z182,(R Z4926 u93 93),Z182,Z182⟩,⟨(R (R Z1248 u86 86) u96 96),(R (R (R Z5715 u93 93) u96 96) u126 126),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨(R u45 Z2331 45),Z7665,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3653⟩,⟨⟨Z459,(R Z5198 u96 96),Z459,Z459⟩,⟨Z1578,(R Z5809 u126 126),Z1578,Z1578⟩,(R u49 Z2588 49),Z3885⟩,⟨⟨(R u16 Z787 16),(R (R Z5363 u93 93) u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u45 Z1892 45),Z6781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u90 Z2987 90),(R (R (R Z4538 u56 56) u93 93) u120 120)⟩,⟨⟨Z1032,(R Z5521 u93 93),Z1032,Z1032⟩,⟨Z2178,Z7190,Z2178,Z2178⟩,Z3270,Z4794⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4839 u96 96),Z35,Z35⟩,⟨Z1102,Z5578,Z1102,Z1102⟩,⟨(R u107 Z2238 107),Z7427,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3415⟩,⟨⟨(R Z269 u14 14),(R (R Z4975 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1357 90),(R (R (R Z5747 u56 56) u93 93) u120 120),(R u90 Z1357 90),(R u90 Z1357 90)⟩,Z2456,Z3719⟩,⟨⟨(R u107 Z545 107),Z5249,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u16 Z1633 16),(R (R Z5847 u56 56) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R Z2677 u120 120),Z4100⟩,⟨⟨Z936,(R (R Z5408 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1992 u70 70),(R Z6933 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z3074,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4862 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1177,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1177,Z1177⟩,⟨(R u107 Z2270 107),Z7507,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3517⟩,⟨⟨Z347,(R Z5016 u96 96),Z347,Z347⟩,⟨Z1420,(R Z5765 u96 96),Z1420,Z1420⟩,(R u113 Z2511 113),Z3794⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5273 u56 56) u96 96) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1778,Z5903,Z1778,Z1778⟩,Z2751,Z4234⟩,⟨⟨Z990,(R (R Z5459 u86 86) u93 93),Z990,Z990⟩,⟨Z2050,(R Z6975 u70 70),Z2050,Z2050⟩,(R u109 Z3145 109),Z4739⟩⟩,⟨⟨⟨Z164,(R (R Z4890 u56 56) u120 120),Z164,Z164⟩,⟨Z1199,(R (R Z5698 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2315 109),Z7628,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨Z386,Z5044,Z386,Z386⟩,⟨Z1459,(R (R Z5786 u96 96) u126 126),Z1459,Z1459⟩,(R u49 Z2531 49),Z3873⟩,⟨⟨(R u16 Z732 16),(R (R Z5307 u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1859,Z6438,Z1859,Z1859⟩,(R Z2837 u120 120),Z4374⟩,⟨⟨Z1007,(R Z5491 u86 86),Z1007,Z1007⟩,⟨(R Z2098 u120 120),Z7083,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3242,Z4775⟩⟩,⟨⟨⟨Z187,Z4932,Z187,Z187⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z5720 u93 93),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨(R u45 Z2337 45),Z7679,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3671⟩,⟨⟨(R u78 Z486 78),(R (R Z5204 u56 56) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1582,(R (R Z5819 u56 56) u120 120),Z1582,Z1582⟩,(R u113 Z2605 113),Z3984⟩,⟨⟨(R u16 Z797 16),(R (R (R Z5369 u56 56) u93 93) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u109 Z1931 109),Z6806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u43 Z3005 43),(R Z4568 u96 96)⟩,⟨⟨Z1038,(R Z5537 u93 93),Z1038,Z1038⟩,⟨Z2204,Z7226,Z2204,Z2204⟩,Z3277,(R (R Z4802 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4812 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1044,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1044,Z1044⟩,⟨(R u43 Z2217 43),Z7399,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z194,(R (R Z4948 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1306 u93 93),(R Z5727 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7747,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3682⟩,⟨⟨(R u78 Z498 78),(R Z5217 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1588,Z5827,Z1588,Z1588⟩,Z2628,(R Z4010 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,Z6824,Z1950,Z1950⟩,(R u107 Z3037 107),Z4602⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4846,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5584 u126 126),Z1114,Z1114⟩,⟨(R u43 Z2243 43),Z7448,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3471⟩,⟨⟨Z328,(R (R Z4998 u56 56) u120 120),Z328,Z328⟩,⟨Z1368,(R Z5754 u96 96),Z1368,Z1368⟩,(R Z2484 u80 80),Z3737⟩,⟨⟨(R u107 Z556 107),(R (R Z5258 u93 93) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5855 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2708 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z960,(R (R (R Z5413 u56 56) u120 120) u126 126),Z960,Z960⟩,⟨Z2017,(R Z6942 u70 70),Z2017,Z2017⟩,Z3091,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4867 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5677,Z1184,Z1184⟩,⟨(R u107 Z2275 107),Z7570,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3540⟩,⟨⟨Z354,(R Z5027 u126 126),Z354,Z354⟩,⟨Z1431,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1431,Z1431⟩,(R u113 Z2516 113),Z3830⟩,⟨⟨Z618,Z5279,Z618,Z618⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),Z4244⟩,⟨⟨Z995,(R Z5476 u86 86),Z995,Z995⟩,⟨Z2064,(R Z6994 u70 70),Z2064,Z2064⟩,(R Z3181 u30 30),Z4746⟩⟩,⟨⟨⟨Z173,(R (R Z4898 u56 56) u120 120),Z173,Z173⟩,⟨Z1206,(R (R Z5704 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u109 Z2324 109),Z7639,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3619⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z5051 u56 56) u120 120),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1490 u30 30),(R Z5794 u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2552 113),Z3878⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5323 u56 56) u86 86) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1879,(R Z6721 u70 70),Z1879,Z1879⟩,Z2946,Z4494⟩,⟨⟨Z1019,(R Z5500 u86 86),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7111,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3261,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u86 86),(R Z5557 u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z2227 107),Z7413,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3322⟩,⟨⟨(R u65 Z232 65),(R Z4960 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5735 u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7765,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3707⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5223,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1617,Z5831,Z1617,Z1617⟩,(R Z2651 u56 56),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5392,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,Z6865,Z1962,Z1962⟩,Z3052,(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4851 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1159,(R Z5658 u93 93),Z1159,Z1159⟩,⟨(R u43 Z2247 43),Z7484,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3491⟩,⟨⟨Z335,(R Z5006 u93 93),Z335,Z335⟩,⟨Z1409,(R Z5758 u96 96),Z1409,Z1409⟩,(R u49 Z2496 49),Z3759⟩,⟨⟨(R u16 Z576 16),(R Z5263 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1742,(R (R Z5863 u56 56) u120 120),Z1742,Z1742⟩,(R u113 Z2718 113),(R Z4194 u86 86)⟩,⟨⟨Z981,(R (R (R Z5427 u56 56) u86 86) u120 120),Z981,Z981⟩,⟨Z2032,(R Z6959 u70 70),Z2032,Z2032⟩,Z3103,(R (R (R Z4714 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R (R Z5683 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u45 Z2299 45),Z7577,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3572⟩,⟨⟨Z365,Z5033,Z365,Z365⟩,⟨(R u90 Z1442 90),(R Z5776 u96 96),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2521 113),Z3858⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5288 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2827,(R Z4338 u86 86)⟩,⟨⟨Z1000,(R Z5482 u86 86),Z1000,Z1000⟩,⟨Z2079,(R Z7012 u70 70),Z2079,Z2079⟩,Z3211,Z4750⟩⟩,⟨⟨⟨Z179,Z4902,Z179,Z179⟩,⟨Z1215,(R (R Z5712 u93 93) u96 96),Z1215,Z1215⟩,⟨(R u109 Z2328 109),Z7660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3637⟩,⟨⟨(R u1 Z423 1),Z5055,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1575,(R (R Z5803 u56 56) u120 120),Z1575,Z1575⟩,(R u113 Z2557 113),Z3882⟩,⟨⟨(R u16 Z784 16),Z5357,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1887,Z6738,Z1887,Z1887⟩,(R Z2971 u26 26),(R Z4508 u126 126)⟩,⟨⟨Z1027,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1027,Z1027⟩,⟨Z2175,Z7116,Z2175,Z2175⟩,Z3265,(R Z4789 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4824 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z5572,Z1098,Z1098⟩,⟨(R u107 Z2232 107),Z7423,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3357⟩,⟨⟨(R Z244 u70 70),(R Z4965 u86 86),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R (R Z5743 u56 56) u93 93) u120 120),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3713⟩,⟨⟨(R u43 Z522 43),(R (R Z5231 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5839 u56 56) u120 120),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,Z2674,(R Z4042 u126 126)⟩,⟨⟨(R Z907 u26 26),Z5403,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1969,(R Z6902 u70 70),Z1969,Z1969⟩,Z3067,Z4674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4857 u93 93) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R Z5664 u96 96),Z1167,Z1167⟩,⟨(R u43 Z2251 43),Z7495,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3498⟩,⟨⟨Z343,(R Z5011 u93 93),Z343,Z343⟩,⟨Z1413,(R Z5762 u96 96),Z1413,Z1413⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨Z593,(R Z5269 u96 96),Z593,Z593⟩,⟨Z1768,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1768,Z1768⟩,(R u113 Z2726 113),(R Z4216 u96 96)⟩,⟨⟨Z986,(R Z5449 u86 86),Z986,Z986⟩,⟨Z2047,(R Z6971 u70 70),Z2047,Z2047⟩,(R u45 Z3115 45),(R Z4732 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4881 u126 126),Z159,Z159⟩,⟨Z1196,(R Z5691 u126 126),Z1196,Z1196⟩,⟨(R u45 Z2311 45),Z7595,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3595⟩,⟨⟨(R u16 Z370 16),Z5041,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u90 Z1453 90),(R (R (R Z5783 u56 56) u96 96) u120 120),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u49 Z2527 49),Z3863⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5301 u126 126),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,(R Z2834 u120 120),(R Z4358 u86 86)⟩,⟨⟨Z1004,(R Z5487 u86 86),Z1004,Z1004⟩,⟨Z2088,(R Z7036 u70 70),Z2088,Z2088⟩,Z3238,Z4772⟩⟩,⟨⟨⟨Z184,(R Z4927 u96 96),Z184,Z184⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R Z5716 u93 93) u96 96),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨(R u45 Z2332 45),Z7668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3654⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5200,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1579,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1579,Z1579⟩,(R u49 Z2590 49),Z3886⟩,⟨⟨(R u16 Z794 16),(R Z5365 u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u109 Z1918 109),Z6788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u90 Z2988 90),(R (R (R Z4540 u56 56) u93 93) u120 120)⟩,⟨⟨Z1034,(R Z5522 u96 96),Z1034,Z1034⟩,⟨Z2201,Z7195,Z2201,Z2201⟩,Z3271,(R (R Z4795 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5579 u126 126),Z1105,Z1105⟩,⟨(R u107 Z2239 107),Z7429,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3417⟩,⟨⟨Z300,(R Z4991 u93 93),Z300,Z300⟩,⟨Z1360,(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),Z1360,Z1360⟩,Z2475,Z3721⟩,⟨⟨(R u107 Z547 107),Z5252,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u16 Z1642 16),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R Z2679 u120 120),Z4102⟩,⟨⟨Z941,Z5409,Z941,Z941⟩,⟨(R Z1993 u70 70),(R Z6934 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z3075,Z4684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4863 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1179,(R Z5671 u96 96),Z1179,Z1179⟩,⟨(R u107 Z2271 107),Z7508,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3521⟩,⟨⟨Z348,(R (R (R Z5017 u56 56) u96 96) u120 120),Z348,Z348⟩,⟨Z1421,(R (R Z5766 u96 96) u126 126),Z1421,Z1421⟩,(R u113 Z2512 113),Z3799⟩,⟨⟨(R Z614 u80 80),(R Z5274 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1779,Z5978,Z1779,Z1779⟩,Z2754,Z4236⟩,⟨⟨Z991,(R (R (R (R Z5460 u56 56) u86 86) u93 93) u120 120),Z991,Z991⟩,⟨Z2051,(R Z6977 u70 70),Z2051,Z2051⟩,(R (R Z3153 u93 93) u126 126),(R Z4740 u93 93)⟩⟩,⟨⟨⟨Z165,(R (R Z4894 u56 56) u120 120),Z165,Z165⟩,⟨Z1201,Z5699,Z1201,Z1201⟩,⟨(R u109 Z2316 109),Z7629,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3615⟩,⟨⟨Z389,(R Z5045 u126 126),Z389,Z389⟩,⟨Z1477,(R Z5787 u96 96),Z1477,Z1477⟩,(R u49 Z2532 49),Z3874⟩,⟨⟨Z750,(R (R (R Z5308 u56 56) u120 120) u126 126),Z750,Z750⟩,⟨Z1861,Z6442,Z1861,Z1861⟩,(R Z2838 u120 120),Z4376⟩,⟨⟨Z1008,(R Z5494 u86 86),Z1008,Z1008⟩,⟨Z2102,Z7095,Z2102,Z2102⟩,Z3244,Z4776⟩⟩,⟨⟨⟨Z188,(R (R Z4933 u56 56) u120 120),Z188,Z188⟩,⟨Z1254,(R (R (R Z5721 u56 56) u93 93) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2356 109),Z7680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3672⟩,⟨⟨(R u90 Z488 90),(R Z5208 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1584,(R Z5821 u126 126),Z1584,Z1584⟩,(R u113 Z2613 113),(R Z3990 u86 86)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z5371 u93 93) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1939,Z6808,Z1939,Z1939⟩,(R u43 Z3009 43),(R Z4570 u96 96)⟩,⟨⟨Z1039,(R Z5542 u96 96),Z1039,Z1039⟩,⟨Z2205,Z7233,Z2205,Z2205⟩,Z3280,(R Z4805 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1065,(R Z5548 u96 96),Z1065,Z1065⟩,⟨(R u43 Z2222 43),Z7401,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4954 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R (R Z5728 u56 56) u93 93) u120 120),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7750,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3683⟩,⟨⟨(R u90 Z499 90),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1591,(R (R Z5828 u56 56) u120 120),Z1591,Z1591⟩,Z2636,(R Z4012 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5385,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,Z6827,Z1955,Z1955⟩,(R u107 Z3042 107),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4847 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u30 30),(R (R Z5653 u93 93) u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u43 Z2244 43),Z7449,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3472⟩,⟨⟨Z330,(R (R Z5002 u93 93) u96 96),Z330,Z330⟩,⟨Z1371,(R Z5755 u96 96),Z1371,Z1371⟩,(R Z2485 u80 80),Z3739⟩,⟨⟨(R u107 Z557 107),(R Z5259 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5857 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2712 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z967,(R Z5415 u126 126),Z967,Z967⟩,⟨Z2018,(R Z6947 u70 70),Z2018,Z2018⟩,Z3100,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4871,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,(R Z5678 u126 126),Z1185,Z1185⟩,⟨(R u107 Z2276 107),Z7573,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3543⟩,⟨⟨(R u16 Z355 16),Z5028,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1432,(R Z5771 u96 96),Z1432,Z1432⟩,(R u113 Z2517 113),Z3847⟩,⟨⟨(R u45 Z634 45),(R (R Z5281 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1815 107),Z6298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787,(R Z4274 u96 96)⟩,⟨⟨Z996,(R (R (R Z5477 u56 56) u86 86) u120 120),Z996,Z996⟩,⟨Z2067,(R Z6996 u70 70),Z2067,Z2067⟩,(R Z3182 u30 30),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4899 u56 56) u120 120) u126 126),Z175,Z175⟩,⟨Z1209,(R (R Z5708 u93 93) u96 96),Z1209,Z1209⟩,⟨(R u109 Z2325 109),Z7644,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3620⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R (R Z5052 u56 56) u120 120) u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1572,Z5796,Z1572,Z1572⟩,(R u113 Z2553 113),Z3879⟩,⟨⟨Z776,Z5335,Z776,Z776⟩,⟨Z1882,(R Z6727 u70 70),Z1882,Z1882⟩,Z2958,Z4496⟩,⟨⟨Z1021,(R (R Z5501 u86 86) u126 126),Z1021,Z1021⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7113,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3262,(R Z4782 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5561,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z2228 107),Z7415,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3326⟩,⟨⟨(R u65 Z233 65),(R Z4961 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5738 u93 93),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7851,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3708⟩,⟨⟨(R u78 Z503 78),(R Z5224 u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1618,(R (R Z5832 u56 56) u120 120),Z1618,Z1618⟩,Z2652,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5393 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,Z6868,Z1964,Z1964⟩,Z3056,(R Z4642 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4854 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1160,Z1160⟩,⟨(R u43 Z2248 43),Z7488,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3493⟩,⟨⟨Z336,(R Z5007 u93 93),Z336,Z336⟩,⟨Z1410,(R (R Z5759 u96 96) u126 126),Z1410,Z1410⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5264 u56 56) u93 93) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1754,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1754,Z1754⟩,(R u113 Z2719 113),(R Z4196 u86 86)⟩,⟨⟨Z983,(R Z5428 u86 86),Z983,Z983⟩,⟨Z2041,(R Z6961 u70 70),Z2041,Z2041⟩,Z3104,(R (R (R Z4716 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z5684,Z1191,Z1191⟩,⟨(R u45 Z2300 45),Z7590,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3581⟩,⟨⟨Z366,(R Z5034 u126 126),Z366,Z366⟩,⟨(R u90 Z1443 90),(R Z5778 u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u49 Z2523 49),Z3859⟩,⟨⟨(R u109 Z657 109),(R (R Z5294 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1833,Z6410,Z1833,Z1833⟩,Z2828,(R Z4350 u86 86)⟩,⟨⟨Z1001,(R Z5483 u86 86),Z1001,Z1001⟩,⟨Z2080,(R Z7021 u70 70),Z2080,Z2080⟩,Z3234,Z4768⟩⟩,⟨⟨⟨Z180,(R Z4903 u126 126),Z180,Z180⟩,⟨Z1218,(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z1218,Z1218⟩,⟨Z2329,Z7662,Z2329,Z2329⟩,Z3639⟩,⟨⟨(R u65 Z440 65),(R Z5056 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,(R (R Z5807 u56 56) u120 120),Z1576,Z1576⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨(R u16 Z785 16),Z5358,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1888,Z6760,Z1888,Z1888⟩,(R u90 Z2976 90),(R (R Z4514 u93 93) u96 96)⟩,⟨⟨Z1028,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1028,Z1028⟩,⟨Z2176,Z7133,Z2176,Z2176⟩,Z3267,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,(R (R Z5573 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u107 Z2233 107),Z7424,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨Z263,Z4967,Z263,Z263⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5744 u93 93),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R u43 Z531 43),(R Z5247 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1622 u93 93) u96 96),Z5844,(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,(R Z2675 u120 120),(R Z4044 u126 126)⟩,⟨⟨(R Z908 u26 26),(R (R Z5404 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1981,(R Z6905 u70 70),Z1981,Z1981⟩,Z3068,Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4858 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1169,(R Z5666 u96 96),Z1169,Z1169⟩,⟨(R u43 Z2252 43),Z7501,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3506⟩,⟨⟨Z344,(R Z5013 u96 96),Z344,Z344⟩,⟨Z1418,(R Z5763 u96 96),Z1418,Z1418⟩,(R u113 Z2509 113),Z3764⟩,⟨⟨Z599,(R Z5271 u96 96),Z599,Z599⟩,⟨Z1772,(R (R Z5870 u56 56) u120 120),Z1772,Z1772⟩,Z2734,Z4220⟩,⟨⟨Z988,(R (R (R Z5450 u56 56) u86 86) u120 120),Z988,Z988⟩,⟨Z2048,(R Z6972 u70 70),Z2048,Z2048⟩,(R u45 Z3121 45),Z4734⟩⟩,⟨⟨⟨Z160,(R (R Z4885 u56 56) u120 120),Z160,Z160⟩,⟨Z1197,Z5693,Z1197,Z1197⟩,⟨(R u45 Z2312 45),Z7596,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3596⟩,⟨⟨(R u16 Z371 16),Z5042,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u90 Z1454 90),(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u49 Z2529 49),Z3866⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5303 u56 56) u120 120),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1856,Z6430,Z1856,Z1856⟩,(R Z2835 u120 120),(R Z4360 u86 86)⟩,⟨⟨Z1005,(R Z5489 u86 86),Z1005,Z1005⟩,⟨Z2090,Z7041,Z2090,Z2090⟩,Z3239,(R Z4773 u93 93)⟩⟩,⟨⟨⟨Z185,Z4929,Z185,Z185⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R Z5718 u93 93),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨(R u45 Z2334 45),Z7669,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3656⟩,⟨⟨(R Z483 u26 26),Z5202,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1580,(R (R Z5813 u56 56) u120 120),Z1580,Z1580⟩,(R u49 Z2591 49),Z3974⟩,⟨⟨(R u16 Z795 16),(R Z5367 u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u109 Z1924 109),Z6794,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u90 Z2992 90),(R Z4558 u96 96)⟩,⟨⟨Z1036,Z5527,Z1036,Z1036⟩,⟨Z2202,Z7215,Z2202,Z2202⟩,Z3274,(R Z4797 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5581 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u107 Z2240 107),Z7430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3418⟩,⟨⟨Z308,Z4994,Z308,Z308⟩,⟨Z1362,(R (R (R Z5749 u56 56) u93 93) u120 120),Z1362,Z1362⟩,Z2478,Z3722⟩,⟨⟨(R u107 Z548 107),Z5253,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u16 Z1644 16),(R (R Z5849 u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R Z2680 u120 120),Z4104⟩,⟨⟨Z954,(R Z5410 u126 126),Z954,Z954⟩,⟨(R Z1994 u70 70),(R Z6936 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z3077,(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4864 u56 56) u96 96) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z5672,Z1180,Z1180⟩,⟨(R u107 Z2272 107),Z7526,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3525⟩,⟨⟨Z349,(R Z5018 u96 96),Z349,Z349⟩,⟨Z1422,(R Z5767 u96 96),Z1422,Z1422⟩,(R u113 Z2513 113),Z3800⟩,⟨⟨Z615,(R (R Z5275 u96 96) u126 126),Z615,Z615⟩,⟨Z1780,(R Z6050 u70 70),Z1780,Z1780⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z992,(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z992,Z992⟩,⟨Z2053,(R Z6978 u70 70),Z2053,Z2053⟩,Z3169,(R Z4741 u96 96)⟩⟩,⟨⟨⟨Z166,Z4895,Z166,Z166⟩,⟨Z1202,(R Z5700 u126 126),Z1202,Z1202⟩,⟨(R u109 Z2317 109),Z7631,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3616⟩,⟨⟨Z398,Z5046,Z398,Z398⟩,⟨(R Z1487 u30 30),(R (R Z5788 u96 96) u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨(R Z772 u80 80),(R (R Z5309 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,Z6446,Z1862,Z1862⟩,(R u49 Z2902 49),Z4404⟩,⟨⟨Z1010,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1010,Z1010⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7107,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3246,Z4778⟩⟩,⟨⟨⟨Z189,(R Z4935 u126 126),Z189,Z189⟩,⟨(R Z1276 u26 26),(R Z5722 u93 93),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 Z2357 109),Z7682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3675⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5210 u86 86),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1585,Z5823,Z1585,Z1585⟩,(R u113 Z2614 113),(R Z3992 u86 86)⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z5374 u96 96),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1943,Z6816,Z1943,Z1943⟩,(R u43 Z3018 43),(R Z4572 u96 96)⟩,⟨⟨Z1040,(R Z5543 u96 96),Z1040,Z1040⟩,⟨(R u43 Z2213 43),Z7234,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3283,(R Z4808 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4815 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u93 93),(R (R Z5549 u96 96) u126 126),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨(R u43 Z2225 43),Z7406,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z4955 u86 86) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5729 u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7761,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3684⟩,⟨⟨Z500,(R Z5219 u86 86),Z500,Z500⟩,⟨Z1615,Z5829,Z1615,Z1615⟩,Z2648,Z4030⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5386 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,Z6844,Z1956,Z1956⟩,(R u107 Z3044 107),Z4630⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z5655 u93 93),Z1148,Z1148⟩,⟨(R u43 Z2245 43),Z7464,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3488⟩,⟨⟨Z331,(R Z5003 u93 93),Z331,Z331⟩,⟨Z1385,(R Z5756 u96 96),Z1385,Z1385⟩,(R Z2486 u80 80),Z3756⟩,⟨⟨(R u107 Z558 107),(R Z5260 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2713 113),(R Z4116 u126 126)⟩,⟨⟨Z970,(R (R Z5420 u86 86) u93 93),Z970,Z970⟩,⟨Z2021,(R Z6949 u70 70),Z2021,Z2021⟩,Z3101,Z4708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4872 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z5680,Z1188,Z1188⟩,⟨(R u107 Z2277 107),Z7574,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3546⟩,⟨⟨(R u16 Z358 16),Z5030,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1437 u26 26),(R Z5774 u96 96),(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u113 Z2518 113),Z3848⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5286,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1818 107),Z6350,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2807,Z4294⟩,⟨⟨Z998,(R Z5478 u86 86),Z998,Z998⟩,⟨Z2076,(R Z6997 u70 70),Z2076,Z2076⟩,(R Z3183 u30 30),Z4748⟩⟩,⟨⟨⟨Z176,(R (R Z4900 u56 56) u120 120),Z176,Z176⟩,⟨Z1212,(R (R Z5709 u93 93) u96 96),Z1212,Z1212⟩,⟨(R u109 Z2326 109),Z7647,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩,⟨⟨(R u1 Z414 1),(R (R Z5053 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1573,(R (R Z5798 u56 56) u120 120),Z1573,Z1573⟩,(R u113 Z2554 113),Z3880⟩,⟨⟨(R u16 Z782 16),Z5337,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1884,(R Z6730 u70 70),Z1884,Z1884⟩,(R Z2968 u26 26),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z1022,(R Z5502 u86 86),Z1022,Z1022⟩,⟨Z2155,Z7114,Z2155,Z2155⟩,Z3263,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4822 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1094 u93 93),Z5563,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u107 Z2229 107),Z7419,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3351⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R (R Z5739 u56 56) u93 93) u120 120),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3710⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5227,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1619 u93 93) u96 96),(R (R (R Z5833 u56 56) u120 120) u126 126),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,Z2663,Z4038⟩,⟨⟨Z883,(R Z5395 u126 126),Z883,Z883⟩,⟨Z1966,(R Z6889 u70 70),Z1966,Z1966⟩,Z3063,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4855 u56 56) u93 93) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R (R Z5661 u93 93) u126 126),Z1164,Z1164⟩,⟨(R u43 Z2249 43),Z7489,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3495⟩,⟨⟨Z340,(R (R (R Z5008 u56 56) u93 93) u120 120),Z340,Z340⟩,⟨Z1411,(R Z5760 u96 96),Z1411,Z1411⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨Z579,(R Z5267 u93 93),Z579,Z579⟩,⟨Z1755,(R (R Z5865 u56 56) u120 120),Z1755,Z1755⟩,(R u113 Z2720 113),(R Z4210 u93 93)⟩,⟨⟨Z984,(R Z5430 u86 86),Z984,Z984⟩,⟨Z2043,(R Z6963 u70 70),Z2043,Z2043⟩,Z3105,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4879 u56 56) u120 120),Z139,Z139⟩,⟨Z1193,(R Z5685 u126 126),Z1193,Z1193⟩,⟨(R u45 Z2301 45),Z7592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3589⟩,⟨⟨(R u16 Z367 16),Z5035,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1447,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1447,Z1447⟩,(R u49 Z2524 49),Z3860⟩,⟨⟨(R u109 Z659 109),Z5298,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,Z2831,(R (R (R Z4354 u56 56) u86 86) u120 120)⟩,⟨⟨Z1002,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1002,Z1002⟩,⟨Z2084,(R Z7031 u70 70),Z2084,Z2084⟩,Z3235,(R Z4769 u86 86)⟩⟩,⟨⟨⟨Z181,(R Z4922 u86 86),Z181,Z181⟩,⟨(R Z1227 u56 56),(R (R Z5714 u93 93) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z2330 45),Z7663,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3652⟩,⟨⟨Z455,Z5196,Z455,Z455⟩,⟨Z1577,Z5808,Z1577,Z1577⟩,(R u49 Z2579 49),Z3884⟩,⟨⟨(R u16 Z786 16),(R Z5361 u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1890,Z6779,Z1890,Z1890⟩,(R u90 Z2982 90),(R Z4536 u93 93)⟩,⟨⟨Z1031,(R (R Z5508 u86 86) u126 126),Z1031,Z1031⟩,⟨Z2177,Z7148,Z2177,Z2177⟩,Z3268,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4838 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z5577 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u107 Z2234 107),Z7426,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3376⟩,⟨⟨(R Z268 u14 14),(R Z4968 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z5745 u93 93) u126 126),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,Z2435,Z3718⟩,⟨⟨(R u107 Z542 107),(R Z5248 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u16 Z1631 16),(R Z5845 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R Z2676 u120 120),(R Z4082 u96 96)⟩,⟨⟨(R Z932 u86 86),Z5405,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1991 u70 70),(R Z6910 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z3073,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4860 u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1176,(R Z5667 u96 96),Z1176,Z1176⟩,⟨(R u107 Z2269 107),Z7502,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3510⟩,⟨⟨Z346,(R Z5015 u96 96),Z346,Z346⟩,⟨Z1419,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1419,Z1419⟩,(R u113 Z2510 113),Z3769⟩,⟨⟨(R Z612 u80 80),(R Z5272 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1775,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1775,Z1775⟩,Z2742,Z4232⟩,⟨⟨Z989,(R Z5451 u86 86),Z989,Z989⟩,⟨Z2049,(R Z6974 u70 70),Z2049,Z2049⟩,(R u109 Z3143 109),(R Z4736 u86 86)⟩⟩,⟨⟨⟨Z162,Z4889,Z162,Z162⟩,⟨Z1198,(R (R Z5694 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u109 Z2314 109),Z7608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨Z385,(R (R Z5043 u56 56) u120 120),Z385,Z385⟩,⟨(R u90 Z1455 90),(R (R (R Z5785 u56 56) u96 96) u120 120),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2530 49),Z3868⟩,⟨⟨Z724,(R Z5305 u126 126),Z724,Z724⟩,⟨Z1858,Z6434,Z1858,Z1858⟩,(R Z2836 u120 120),(R (R Z4364 u86 86) u126 126)⟩,⟨⟨Z1006,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1006,Z1006⟩,⟨Z2093,Z7070,Z2093,Z2093⟩,Z3241,(R Z4774 u96 96)⟩⟩,⟨⟨⟨Z186,Z4931,Z186,Z186⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5719 u93 93),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u45 Z2335 45),Z7678,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3658⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5203,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1581,(R Z5814 u126 126),Z1581,Z1581⟩,(R u113 Z2602 113),Z3976⟩,⟨⟨(R u16 Z796 16),(R Z5368 u93 93),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z1925 109),Z6801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2993 u126 126),(R Z4560 u96 96)⟩,⟨⟨Z1037,(R Z5536 u93 93),Z1037,Z1037⟩,⟨Z2203,Z7217,Z2203,Z2203⟩,Z3276,(R Z4801 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4844,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1108,Z1108⟩,⟨(R u107 Z2241 107),Z7432,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3460⟩,⟨⟨Z309,Z4996,Z309,Z309⟩,⟨Z1363,(R (R Z5750 u93 93) u126 126),Z1363,Z1363⟩,Z2482,Z3733⟩,⟨⟨(R u107 Z551 107),(R (R Z5254 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1647 u30 30),(R Z5850 u126 126),(R Z1647 u30 30),(R Z1647 u30 30)⟩,(R u49 Z2688 49),(R (R Z4105 u56 56) u120 120)⟩,⟨⟨Z957,Z5411,Z957,Z957⟩,⟨(R Z1995 u70 70),(R Z6938 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z3078,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4865 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z5673,Z1181,Z1181⟩,⟨(R u107 Z2273 107),Z7527,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3531⟩,⟨⟨Z352,(R Z5020 u96 96),Z352,Z352⟩,⟨Z1423,(R Z5768 u96 96),Z1423,Z1423⟩,(R u113 Z2514 113),Z3823⟩,⟨⟨(R Z616 u80 80),(R Z5276 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1781,Z6118,Z1781,Z1781⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z993,(R Z5473 u86 86),Z993,Z993⟩,⟨Z2054,(R Z6979 u70 70),Z2054,Z2054⟩,Z3179,Z4742⟩⟩,⟨⟨⟨Z167,(R Z4896 u126 126),Z167,Z167⟩,⟨Z1203,(R (R Z5702 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2322 109),Z7632,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3617⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z5047 u56 56) u120 120),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1488 u30 30),Z5790,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2550 113),Z3876⟩,⟨⟨(R Z773 u80 80),(R Z5310 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1870,Z6673,Z1870,Z1870⟩,(R u113 Z2924 113),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1016,(R Z5498 u86 86),Z1016,Z1016⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7108,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3258,Z4779⟩⟩,⟨⟨⟨Z190,Z4936,Z190,Z190⟩,⟨(R Z1278 u26 26),(R (R Z5723 u93 93) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7683,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3677⟩,⟨⟨(R u78 Z496 78),(R (R Z5211 u86 86) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1586,(R (R Z5824 u56 56) u120 120),Z1586,Z1586⟩,(R u113 Z2616 113),Z4002⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5375 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1944,Z6817,Z1944,Z1944⟩,(R u107 Z3031 107),(R (R (R Z4574 u56 56) u96 96) u120 120)⟩,⟨⟨Z1041,(R Z5545 u96 96),Z1041,Z1041⟩,⟨(R u43 Z2214 43),Z7253,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3296,(R (R (R Z4809 u56 56) u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19170 ok19170)
