import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s38933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 7674755366246876266558) (lf 90117)) (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (node (lf 4228259873) (lf 8633913996089433210934) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 8781559980984648679432) (lf 6913040483) (lf 6913040483))) (node (node (lf 756683911430455428) (lf 3457381) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 8633832917002489233436) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 9371999934020294885434) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 8781343814799604269076) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8855247895680004816936) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 9371981933915436531796) (lf 1958095) (lf 1958095)) (node (lf 132507124760752) (lf 7674566195271317061658) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590957988797898440714) (lf 128653330300956) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3691307031) (lf 1080958476085690412) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748167) (lf 972881980969123902) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 7674755351953225105444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3457347) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 125358016593996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 5682272791614206427148) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 9371783744745506291740) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1144030862041055304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 7453250299084138692628) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 1026913083077722152) (lf 12013707411) (lf 12013707411)) (node (lf 7583703087) (lf 1008898681950765096) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 9371981940512506298464) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7453223284083444187168) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305635348) (lf 131952670539816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107989974220062870) (lf 8855446056262632734764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348809) (lf 7010438362724686807048) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 126458199326806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 918836583665827898) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7231844329804901122060) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 8486457122796149047324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1035953265466703944) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 7010483406417541988374) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283283) (lf 1026919680415924276) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 8043744278822639026216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 738667312957390860) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 7969849211738563002400) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 963869282075738164) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 7305649318299359805448) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 7674737340853250474026) (lf 3293467) (lf 3293467)))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 131956697071716) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 9371900854828492554298) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 7453367388276404027404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 10469212171) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 9372026939125384740892) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 7305793441184017317910) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488019) (lf 128651921014856) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 819749695013699628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308434414017740820) (lf 747687706351681572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 7969759141945038684196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214830097) (lf 117659958689846) (lf 2214830097) (lf 2214830097)) (node (lf 8523341879) (lf 8855401024664405458996) (lf 8523341879) (lf 8523341879)) (node (lf 1008926177661403294) (lf 7674638242969750470664) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8781623061066245931070) (lf 155659)) (node (lf 12013854883) (lf 14227767368) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1035927976699035702) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 8412490002516081475612) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 1008918473160097864) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139978) (lf 6493974571253223391252) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14026940553) (lf 15033524320) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 7822239234749645635624) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 8855419057754612645974) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007715) (lf 7453277323980437848090) (lf 1007715) (lf 1007715))) (node (node (lf 120407194820755) (lf 98967321215016) (lf 120407194820755) (lf 120407194820755)) (node (lf 65425170161703) (lf 8855355984270085161004) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415303) (lf 5682227753418909384712) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 7231916401692590342182) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 125905424130211) (lf 139651667968076) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734412128323) (lf 9371909859828724056118) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 6125012663782550487052) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831861283) (lf 981870486714122268) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206375243971) (lf 1053959967663112264) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 7305766418486741418004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 1053934680841994280) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 1080956277062434856) (lf 7583703081) (lf 7583703081)) (node (lf 1008921229322190992) (lf 8634112179761805312100) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 7453232291282698944544) (lf 958517) (lf 958517))) (node (node (lf 10805813403) (lf 102266124582956) (lf 10805813403) (lf 10805813403)) (node (lf 450601) (lf 8634112148975479734316) (lf 450601) (lf 450601)) (node (lf 15101272279) (lf 7674521149379438624776) (lf 15101272279) (lf 15101272279)) (node (lf 3227925) (lf 7969903258232626429990) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 123159932829786) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839618) (lf 1035930175722291258) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577847527) (lf 7010501415318493364236) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 3473789) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8412679153700431380508) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1053968763756265544) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192090799) (lf 7010510428015306260502) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848892909928580) (lf 102263910105146) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 8855446054063609479208) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 738671711003901972) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 7674728328156437577760) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829787) (lf 116560312827956) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 1035926877187407924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101288607) (lf 6494001586253917896712) (lf 15101288607) (lf 15101288607)) (node (lf 3522845) (lf 8781559999676346351658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 8634058113476532584506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128745) (lf 8781559983183671934988) (lf 16175128745) (lf 16175128745))) (node (node (lf 1140957193) (lf 11275427880) (lf 1140957193) (lf 1140957193)) (node (lf 11879686309) (lf 7822194198753371848744) (lf 11879686309) (lf 11879686309)) (node (lf 5302214727) (lf 8855491109851092566092) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 7674737329858134196246) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963870385950048390) (lf 94568469331996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557072917) (lf 7822257251347178405932) (lf 3557072917) (lf 3557072917)) (node (lf 117112149942421) (lf 936838890701586468) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783935) (lf 7453277329477995986980) (lf 17114783935) (lf 17114783935))) (node (node (lf 123705863938193) (lf 126456051843126) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866543) (lf 9371954894725486215220) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144034166482518174) (lf 7453340364479616499720) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3162411) (lf 8781560002974881234992) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 7674755369545411149892) (lf 548883)) (node (lf 8338730055520019054755) (lf 15301640264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619))) (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 97318121824393) (lf 6863008536317934354460) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460473106039095304) (lf 1080976068271767624) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1071985919098699946) (lf 7453205263087864905748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 7822257249148155150376) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 8855464093750886432854) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 7453367395972985421850) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 112161460944936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642742935) (lf 8486457131592242069548) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 7674476113383164837896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (node (lf 95119098552453) (lf 125358553464916) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 7305604284502109274124) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980976582794) (lf 3424627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532266470469812234) (lf 1053928081825792028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043708269824413548682) (lf 1026940568519524424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 7674728321559367811092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1220629) (lf 94567328710700) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8855355982071061905448) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898653840) (lf 9371999957110039068772) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800631) (lf 7010555469509138186272) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805813397) (lf 117659287601196) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 7231844327605877866504) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7969786166841337839658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 131956025983066) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 7822338323837052616762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7453250294686092181516) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8486529180390187106332) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1144042956669141064) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 7969741119849947774998) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954862087519248516) (lf 112159514787912) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550840499) (lf 9372026945722454507560) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 738678308073668640) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 7969903254934091546656) (lf 1040507) (lf 1040507))) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (node (lf 1482925) (lf 7896161325630509187124) (lf 1482925) (lf 1482925)) (node (lf 14698602703) (lf 7453232278088559411208) (lf 14698602703) (lf 14698602703)) (node (lf 3244321) (lf 7674701315354766327856) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 6346436651858344083484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177349128326) (lf 8634085135074296856634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876137) (lf 6051225691885624573972) (lf 1876137) (lf 1876137))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8855211866882985787432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662171696) (lf 6051252716781923729434) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 32437673631771) (lf 10469572636) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112082825364) (lf 909820591069544490) (lf 117112082825364) (lf 117112082825364)) (node (lf 3187075) (lf 7305766427282834440228) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837821505680) (lf 12482838586) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 860289795624386718) (lf 8855473082258443518004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 193520556769312) (lf 7305793433487435923464) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309867) (lf 7453367415764194721854) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7969930297422576746566) (lf 1138821)) (node (lf 55528357437477) (lf 17046683720) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8412670160794827784246) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 3244399) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653541) (lf 8855256896282189807644) (lf 11879653541) (lf 11879653541)) (node (lf 58829979639883) (lf 1026937269984591944) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 6493992585651732906004) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 85771235688476) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 918826688061177896) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 7969903251635556663322) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 123156577386536) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 8412697176895033917484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 7231790284410349322248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 8855473083357955145782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780423) (lf 6125039685380314759180) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 8855355975473992138780) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 1026943867054456904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981059645083369476) (lf 98960878764043) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030800529) (lf 8412670153098246389800) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704933443) (lf 909801899371872264) (lf 5704933443) (lf 5704933443)) (node (lf 2089207) (lf 7231979448788838760480) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 8412553066105004310580) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388194831515674) (lf 6125057697579801018376) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 8781505956480817807402) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 131956428636256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 9371864826031473524794) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7969786150348663422988) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292772) (lf 8634112140179386712092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 8634031101774372962380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485231) (lf 7305766419586253045782) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777031044682629126) (lf 125351037042695) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 909815093511405600) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 7453232293481722200100) (lf 1007725) (lf 1007725))) (node (node (lf 1302679) (lf 139650057355316) (lf 1302679) (lf 1302679)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 17114554527) (lf 7674611221371986198536) (lf 17114554527) (lf 17114554527)) (node (lf 3227941) (lf 7453367408067613327408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 7527028272577902870556) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 9371972912422530613306) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7231817312605183361044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 1105992) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 8043591156435308150824) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 8855464092651374805076) (lf 1695947) (lf 1695947)) (node (lf 16175194321) (lf 7010483408616565243930) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738707987) (lf 119857237147676) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309043) (lf 981879282807144492) (lf 4228309043) (lf 4228309043)) (node (lf 12618104419557713788998) (lf 882809988421550142) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 1144019320927797406) (lf 7822257256844736544822) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101206689) (lf 7453376393276635529224) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 7453376422963449479230) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 7969903271426765963326) (lf 155653)) (node (lf 12013838499) (lf 131953878499386) (lf 12013838499) (lf 12013838499)) (node (lf 401441) (lf 954863182198407222) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 7969930263337716285448) (lf 7181475939) (lf 7181475939))) (node (node (lf 92368171745412) (lf 3506533) (lf 92368171745412) (lf 92368171745412)) (node (lf 2751782921) (lf 774704902646890524) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 954875276826345544) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 6051252713483388846100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 14630469639) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 9371756729744811786280) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8855491114249139077204) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7453223280784909303834) (lf 958547) (lf 958547))) (node (node (lf 85232590957989897410068490) (lf 131951865233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7986405415) (lf 7822338316140471222316) (lf 7986405415) (lf 7986405415)) (node (lf 119311441748119) (lf 936856482484977732) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 8781559996377811468324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 126457528238156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 8486466144289054965814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426180) (lf 6124994649384040972300) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438747504683) (lf 918820090991411228) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 981902372551442504) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 7674611227969055965204) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 1026913083346157608) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 1026913080728682536) (lf 3288703017) (lf 3288703017)) (node (lf 132505178579089) (lf 8855491120846208843872) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 6494001599448057430048) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279039888305635340) (lf 139649252048936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653868811560468630) (lf 8634103141776224976940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 7231799291609604079624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 128657222615126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 954865381221662778) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 7305631306099873546252) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 8855392004271011168284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 1053967664244621384) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 7305631311597431685142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670533) (lf 1035926879402246196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026295952) (lf 8486466136592473571368) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698586323) (lf 855760903269236748) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 8781505950983259668512) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 981883680853655604) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101288663) (lf 7453223270889304653832) (lf 15101288663) (lf 15101288663)) (node (lf 3391773) (lf 8781541985277836836906) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 139653278580836) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 8412679170193105797178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7453376395475658784780) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 10470121500) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 6641602578033813061672) (lf 11611234469) (lf 11611234469)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 7453367393773962166294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782145171) (lf 128652189450312) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 792723702625468452) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1720444884832141374) (lf 7010555471708161441828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6509830173) (lf 119858981978166) (lf 6509830173) (lf 6509830173)) (node (lf 69823216705591) (lf 9371909858729212428340) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465285902494) (lf 7969786148149640167432) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3260711) (lf 7969885249331675054128) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 7674737355146901635140) (lf 286731)) (node (lf 15235080355) (lf 14362001480) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 1080963973643829302) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235))) (node (node (lf 352267) (lf 3424615) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 8855211860285916020764) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852041) (lf 1026932871938015304) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 7010483405318030360596) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8855256902879259574312) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 8855446079352376918102) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007699) (lf 7231979445490303877146) (lf 1007699) (lf 1007699))) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841255) (lf 7896161321232462676012) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 5903588682303826657288) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 7453277330577507614758) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 8412724203990356328502) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382180388) (lf 6272586616372495335436) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1008892084880998428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 1080981565829988424) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 7453340371076686266388) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013756563) (lf 1053934681110429736) (lf 12013756563) (lf 12013756563)) (node (lf 7583703057) (lf 1144006672785145896) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360118928) (lf 8855473108646722584676) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 6494019613846566944800) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 11543314476) (lf 10537361557) (lf 10537361557)) (node (lf 434217) (lf 8855473077860397006892) (lf 434217) (lf 434217)) (node (lf 15101272277) (lf 5903651732698609958920) (lf 15101272277) (lf 15101272277)) (node (lf 3293461) (lf 8781559997477323096102) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1053944574500208698) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 7453223273088327909388) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8855401011470265925660) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124496039062568972) (lf 1080990361923141704) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203907735783) (lf 7231871356900223533078) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519248530) (lf 1053944576715079738) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959857203) (lf 8634112146776456478760) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 738672810515529750) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7453376406470775062560) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829783) (lf 117659824472116) (lf 10805829783) (lf 10805829783)) (node (lf 1532085) (lf 1080962874132201524) (lf 1532085) (lf 1532085)) (node (lf 17114603735) (lf 7010510420318724866056) (lf 17114603735) (lf 17114603735)) (node (lf 3522847) (lf 7231979457584931782704) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151171) (lf 8855419042361449857082) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892521) (lf 5682272796012252938260) (lf 1892521) (lf 1892521))) (node (node (lf 2214731789) (lf 11543863340) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 7895981175048344272936) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9372026965513663807564) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 7969885235038023893014) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851398) (lf 98966515908636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363716796102272647188) (lf 8043618180232095678508) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311307415701) (lf 909818392046288934) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718399) (lf 7674638258362913259556) (lf 17114718399) (lf 17114718399))) (node (node (lf 88521290514576) (lf 128655075131446) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551866527) (lf 8486529193584326639668) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7969930285327948841008) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 7969930296323065118788) (lf 548899)) (node (lf 1351717) (lf 15435874376) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8855355989767643299894) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 11879653543) (lf 819740898920677404) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039078920) (lf 963886874261880904) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7584194667) (lf 7674566191972782178324) (lf 7584194667) (lf 7584194667))) (node (node (lf 1204243) (lf 15704612970) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8264979106917989695528) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 7453376403172240179226) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 116559507521576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650887) (lf 5682263782215928414216) (lf 16577650887) (lf 16577650887)) (node (lf 3260685) (lf 7453340380972290916390) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 8634103147273783115830) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 7453178237092054122508) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3473779) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 1080949679992668188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 1035947767908483144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 7453376399873705295892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801187861) (lf 1035922481355735084) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 7896161319033439420456) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7305703374689027883040) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805813389) (lf 119858310889516) (lf 10805813389) (lf 10805813389)) (node (lf 32439015923739) (lf 9371765743541136310324) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558312547387064394) (lf 7305631303900850290696) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277079) (lf 7231979454286396899370) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276964839556) (lf 8043699252721969889338) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15503777959) (lf 7969759128750899150860) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 3408255) (lf 1302667) (lf 1302667)) (node (lf 59926403964965) (lf 8634103132980131954716) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 1144046255204073544) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 7453250300183650320406) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 116553870278663) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 810742495758942252) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 855771897982861344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007723) (lf 8781559994178788212768) (lf 1007723) (lf 1007723))) (node (node (lf 12819095707) (lf 126455917625396) (lf 12819095707) (lf 12819095707)) (node (lf 1482909) (lf 8265096207105371308084) (lf 1482909) (lf 1482909)) (node (lf 17114554583) (lf 7674593206973476683784) (lf 17114554583) (lf 17114554583)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707362447494) (lf 6715371533333206204444) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 9371954898024021098554) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974441) (lf 6125012668180596998164) (lf 1974441) (lf 1974441))) (node (node (lf 3288473609) (lf 12214951990) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 810740296735686696) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 8855446078252865290324) (lf 1712335) (lf 1712335)) (node (lf 13577312605488510795824) (lf 6125039693076896153626) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148056213) (lf 918828887084433452) (lf 12148056213) (lf 12148056213)) (node (lf 118761551593620) (lf 909820591472197674) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195139) (lf 7453340379872779288612) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132496) (lf 112162668904506) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196298414) (lf 9371999930721760002100) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401054597152) (lf 7453367386077380771848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326251) (lf 7674728344649111994430) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8781587036667273412678) (lf 1204357)) (node (lf 55528894308389) (lf 116561923440716) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 8486457137089800208438) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7674512144379207122956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342749833) (lf 9371765730346996776988) (lf 11342749833) (lf 11342749833)) (node (lf 99739700883462732043010058) (lf 1035944469373550664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194661) (lf 7231862348601457147924) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570256915) (lf 810740301231980584) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 954855485617012776) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 9371972933313251541088) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 8781559990880253329434) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 125355600674856) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161190) (lf 8855419034664868462636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7453367402570055188518) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 119861129461846) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 9371981917422762115126) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 6272613637970259607564) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 7896161312436369653788) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 1035951066443415624) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 8781559987581718446100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981059645553156100) (lf 954862086109429812) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 797232803100295312) (lf 8486457129393218813992) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933395) (lf 909801899774525448) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 7305766425083811184672) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 128654404042796) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 8855274923874838855732) (lf 12819325099) (lf 12819325099)) (node (lf 14698569931) (lf 6493992579054663139336) (lf 14698569931) (lf 14698569931)) (node (lf 3195163) (lf 7453367404769078444074) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 139653010145376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 7896161328929044070458) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7231979437793722482700) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (node (lf 11068532859376786292748) (lf 8855473069064303984668) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114362968260748) (lf 8412724216084984234060) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773452495) (lf 7453340372176197894166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777044238822162438) (lf 125353386082376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 8486313016404165951532) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 909815093914058784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 208915397509228) (lf 7674593222366639472676) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1564831) (lf 102266795671606) (lf 1564831) (lf 1564831)) (node (lf 4228341815) (lf 9371900851529957670964) (lf 4228341815) (lf 4228341815)) (node (lf 17114521807) (lf 7231916385199915925512) (lf 17114521807) (lf 17114521807)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454789) (lf 3375461) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782949) (lf 7822176177757792567324) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 8634112156672061128762) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 7305604288900155785236) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436219409) (lf 1138760) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 8264952085320225423400) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 9371972926716181774420) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 7231844337501482516506) (lf 16175194289) (lf 16175194289))) (node (node (lf 85231410240267290920763402) (lf 123155772080156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691405351) (lf 1008900880974020652) (lf 3691405351) (lf 3691405351)) (node (lf 12618104419557713788950) (lf 909831586185822270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (node (lf 9371806279240076607646) (lf 7896044233139708969014) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 7674737351848366751806) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 7969930293024530235454) (lf 286725)) (node (lf 15235063971) (lf 139650460008506) (lf 15235063971) (lf 15235063971)) (node (lf 175926021586976) (lf 981884780365283382) (lf 175926021586976) (lf 175926021586976)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323))) (node (node (lf 92368641532038) (lf 3539301) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670245) (lf 7527046286976412385308) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 963882476215304264) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 6125039689778361270292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 14630469643) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 6863008542915004121128) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412365) (lf 9371999948313946046548) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007735) (lf 7453232287984164061210) (lf 1007735) (lf 1007735))) (node (node (lf 120407060603027) (lf 139648446742556) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 8412634126500250615852) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 936857582399258694) (lf 14564384967) (lf 14564384967)) (node (lf 3227913) (lf 7453250308979743342630) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 128656551526476) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 8634040096878999814198) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 7453160222693544607756) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438613270563) (lf 954848888547246108) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509478091) (lf 1026938369496236104) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 7453277320681902964756) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 1035920282332479528) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 1035920280117641256) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 9371999954911015813216) (lf 132506252353681) (lf 132506252353681)) (node (lf 958565) (lf 7010510433512864399392) (lf 958565) (lf 958565))) (node (node (lf 1279039888305586188) (lf 98967589650476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 450613) (lf 8855464070661142249516) (lf 450613) (lf 450613)) (node (lf 123709622509781) (lf 7305586267904576503816) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178773) (lf 7969885243834116915238) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311429) (lf 981886979388538938) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007367) (lf 7453205258689818394636) (lf 15504007367) (lf 15504007367))) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 9371900838335818137628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1080989262411497544) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 7453205264187376533526) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283269) (lf 1080962875676033076) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961228892078224) (lf 9371927866530652176424) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14295916739) (lf 909804098395127820) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 7305793446681575456800) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112407) (lf 12080185396) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 1008905279020531764) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101288655) (lf 7674584199774221926408) (lf 15101288655) (lf 15101288655)) (node (lf 3440925) (lf 7674755355251759988778) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 128658296356966) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 9371909862027747311674) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 7674755338759085572108) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581133446) (lf 11275395112) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 6715389554328785485864) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8634112166567665778764) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 7674728322658879438870) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 819742003734659206) (lf 131950455947336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187621) (lf 9371765739143089799212) (lf 3557187621) (lf 3557187621)) (node (lf 119311307530437) (lf 891802894427799588) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783983) (lf 7231916400593078714404) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509830161) (lf 123157516910646) (lf 6509830161) (lf 6509830161)) (node (lf 96114251522628260181950494) (lf 8412724202890844700724) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465285836958) (lf 7231979435594699227144) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3309863) (lf 7674755358550294872112) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 7969885260326791331908) (lf 548875)) (node (lf 12013887651) (lf 14630469704) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1144014369366540342) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 97318121824421) (lf 810733699665920028) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095364) (lf 1035940071326974024) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857655943338) (lf 7231844334202947633172) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14027071633) (lf 15301959780) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 9371765736944066543656) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 9371954913417183887446) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007667) (lf 7453340374375221149722) (lf 1007667) (lf 1007667))) (node (node (lf 6862900449933387776138) (lf 102265856147496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 7231754255613330292744) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 8634085132875273601078) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 7010456379322219577356) (lf 15369789637) (lf 15369789637))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1026906483658915868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 1144031961552699464) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929871) (lf 7305793440084505690132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 1080956278606266408) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 7822338313941447966760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 9371981942711529554020) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 7010528447911373914144) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537361549) (lf 112161729380396) (lf 10537361549) (lf 10537361549)) (node (lf 171527438237736) (lf 8855491092258906521644) (lf 171527438237736) (lf 171527438237736)) (node (lf 123159866687700) (lf 7453178234893030866952) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162391) (lf 7010555475006696325162) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 1080966172667084858) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 7969732107153134878732) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531337228) (lf 1144040757645852744) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203907735759) (lf 7305658333195195957270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087049461892) (lf 112155286896647) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 8855473075661373751336) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 909811794976522266) (lf 14430134419) (lf 14430134419)) (node (lf 2023641) (lf 7674737335355692335136) (lf 2023641) (lf 2023641))) (node (node (lf 12819112095) (lf 119858847760436) (lf 12819112095) (lf 12819112095)) (node (lf 1532077) (lf 1144013269854912564) (lf 1532077) (lf 1532077)) (node (lf 17114603727) (lf 7231871349203642138632) (lf 17114603727) (lf 17114603727)) (node (lf 3178785) (lf 7305766433879904206896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 139653681234026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 9371927876426256826426) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974501) (lf 7453160227091591118868) (lf 1974501) (lf 1974501))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 11879686285) (lf 8264916056523206393896) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7674755344256643710998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 100066027552796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170917) (lf 8412553061706957799468) (lf 12148170917) (lf 12148170917)) (node (lf 118761551708356) (lf 909818392448942118) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204243271870) (lf 7969786163542802956324) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1008894837821505680) (lf 131953610063926) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833775) (lf 8855464075059188760628) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 7969849198544423469064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 8781587024572645507120) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 8781587035567761784900) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 15704342600) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 7896161326730020814902) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 11342766217) (lf 7822239228152575868956) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 981901273039798344) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 7969714097152671875092) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 8855274917277769089064) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 8855464095949909688410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 8781541976481743814682) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 117659019165736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322647) (lf 8412679162496524402732) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430036119) (lf 5903624711100845686792) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 7969849215037097885734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 128657088397396) (lf 99517145063557) (lf 99517145063557)) (node (lf 55530505150469) (lf 8855464076158700388406) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909249589412) (lf 7674539165976971395084) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 3506547) (lf 139275) (lf 139275)) (node (lf 129204361732267) (lf 8265060165114212745244) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 1053962166686400584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 7674737328758622568468) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182836931262867980292) (lf 837768495797583924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 8043735271623384268840) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 8855491124144743727206) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7453277327278972731424) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312397) (lf 123156845821996) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751532957909034) (lf 837768491569725492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1558312547387064346) (lf 7453205256490795139080) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8412634134196832010298) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7010555458514021908492) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3441023) (lf 1433739) (lf 1433739)) (node (lf 59926403964941) (lf 8855464061865049227292) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 8412670172889455689804) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 7010555464011580047382) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830836371475) (lf 116553870278667) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 891800695001890848) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 8781587015776552484896) (lf 1007707) (lf 1007707))) (node (node (lf 1302683) (lf 128654940913716) (lf 1302683) (lf 1302683)) (node (lf 1417373) (lf 8412670159695316156468) (lf 1417373) (lf 1417373)) (node (lf 14698602655) (lf 7969741112153366380552) (lf 14698602655) (lf 14698602655)) (node (lf 3178789) (lf 8781505959779352690736) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 6862945485923151052828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442438) (lf 8486529196882861523002) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131956832239784) (lf 6272586620770541846548) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5435957257) (lf 12483354682) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 7822230227550390878248) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 8486529211176512684116) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 6272613645666841002010) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 32437673615379) (lf 116558702215196) (lf 32437673615379) (lf 32437673615379)) (node (lf 99517749035156) (lf 954857684640268332) (lf 99517749035156) (lf 99517749035156)) (node (lf 1761367) (lf 909823889604427824) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7969849213937586257956) (lf 3227907) (lf 3227907))) (node (node (lf 123156108116112) (lf 116560715481146) (lf 123156108116112) (lf 123156108116112)) (node (lf 1144019321196298398) (lf 9372026952319524274228) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101272273) (lf 7674728314962298044424) (lf 15101272273) (lf 15101272273)) (node (lf 3375405) (lf 7969876249829001691198) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8781623065464292442182) (lf 1335429)) (node (lf 55528894341157) (lf 117661435084876) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8855392018564662329398) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653513) (lf 837755297430192156) (lf 11879653513) (lf 11879653513)) (node (lf 99740291179273090748661770) (lf 1053958868151468104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 7453223277486374420500) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 92368037019688) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 963862685005971496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 8634112177562782056544) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 6493992592248802672672) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 126455112319016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220161174) (lf 8412724198492798189612) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 7453151213295266594824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7674728331454972461094) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 9371999931821271629878) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 6493974566855176880140) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 8043735265026314502172) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1053965465221333064) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 5903651740395191353366) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339626131) (lf 963869285364187188) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328744) (lf 8634031081983163662376) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107619411) (lf 666609718516678668) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 7453340377673756033056) (lf 2023639) (lf 2023639))) (node (node (lf 2214846487) (lf 131952938975276) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 918833285130944564) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 7010501413119470108680) (lf 14698569883) (lf 14698569883)) (node (lf 3244315) (lf 7674728333653995716650) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196643) (lf 126459138850916) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630151012419) (lf 8043735281518988918842) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941351) (lf 7453340366678639755276) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 9060286475) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 9371981903129110954012) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713499443340) (lf 8486529206778466173004) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773452463) (lf 7969849206241004863510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044239291965446) (lf 125351037042699) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 8633886968994110799916) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 936836691275677728) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 7969741127546529169444) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 12214403126) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 8412679166894570913844) (lf 8523341883) (lf 8523341883)) (node (lf 17114521759) (lf 7305703361494888349704) (lf 17114521759) (lf 17114521759)) (node (lf 3162407) (lf 7969876242132420296752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756683911430455428) (lf 3391845) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9371981919621785370682) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 7453178241490100633620) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 8486313014205142695976) (lf 3154468903) (lf 3154468903)) (node (lf 1695943) (lf 8634112170965712289876) (lf 1695943) (lf 1695943)) (node (lf 132507191877809) (lf 7305631313796454940698) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309031) (lf 1026915279751938092) (lf 4228309031) (lf 4228309031)) (node (lf 12618104419557713690646) (lf 909831586588475454) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (node (lf 516145) (lf 8412553067204515938358) (lf 516145) (lf 516145)) (node (lf 123709555343520) (lf 7969885227341442498568) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211569) (lf 7969885257028256448574) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 8781587032269226901566) (lf 548869)) (node (lf 11476983971) (lf 13690830920) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1026920777310076982) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 5682263784414951669772) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 6272613642368306118676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 819747495990444072) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 9372026969911710318676) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 7453250302382673575962) (lf 974947) (lf 974947))) (node (node (lf 120409073885339) (lf 94569274638376) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 8633995055385167888428) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384919) (lf 5460866824533992112136) (lf 14564384919) (lf 14564384919)) (node (lf 3260681) (lf 7010555472807673069606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 99517145063587) (lf 131955086458956) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530236715075) (lf 8855401025763917086774) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 6051225687487578062860) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 963856087936204828) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 1035945568885194824) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 7231979442191768993812) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1035920282600914984) (lf 12013723795) (lf 12013723795)) (node (lf 7583703085) (lf 1053934678895558696) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 9372026976508780085344) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958549) (lf 7305658338692754096160) (lf 958549) (lf 958549))) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691421737) (lf 9371972904725949218860) (lf 3691421737) (lf 3691421737)) (node (lf 14564384981) (lf 7453160220494521352200) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 7674755353052736733222) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1026922976333332538) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 7674566187574735667212) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 8043744272225569259548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 1144039658134208584) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 7453223278585886048278) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733704834072708) (lf 1080963975187660854) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466419) (lf 8412724196293774934056) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 720657312494387220) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7453367399271520305184) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551816850933027127318) (lf 112162266251316) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 102816351084699) (lf 1026919677798449204) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114603739) (lf 7969732104954111623176) (lf 17114603739) (lf 17114603739)) (node (lf 3490077) (lf 7969903260431649685546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 131956831289446) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 8412697184591615311930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974503) (lf 7969903243938975268876) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 11274616843) (lf 1187857) (lf 1187857)) (node (lf 11611234445) (lf 774711499716657192) (lf 11611234445) (lf 11611234445)) (node (lf 7449747535) (lf 8855473095452583051340) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 7453376400973216923670) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963857191810515078) (lf 92369446043676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187605) (lf 837764093523214380) (lf 3557187605) (lf 3557187605)) (node (lf 119311307530389) (lf 909817292937314340) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 7305703376888051138596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10625756950164884652048) (lf 125356540198966) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 8855446060660679245876) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465017401502) (lf 7305766411889671651336) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3326247) (lf 7969903263730184568880) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 8781541999571487998020) (lf 286739)) (node (lf 15235113123) (lf 15033172040) (lf 15235113123) (lf 15235113123)) (node (lf 97322144410151951708749891) (lf 7822338321638029361206) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 3359083) (lf 1155211) (lf 1155211)) (node (lf 11342766245) (lf 8855247889082935050268) (lf 11342766245) (lf 11342766245)) (node (lf 12101460469257547055112) (lf 1053954470104891464) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129207784521898) (lf 7305631310497920057364) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 837761894499958824) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 8486529212276024311894) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 7969849208440028119066) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 11274879016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 100617327796375) (lf 8412670155297269645356) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134471) (lf 7453115184498247565320) (lf 14430134471) (lf 14430134471)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 9371954895824997842998) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 7231817308207136849932) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 1035913683047874588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 1008926169741606984) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 7453367392674450538516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 1144006673389568040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 8412634124301227360296) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 8855491123045232099428) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800663) (lf 7453250305681208459296) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223348365) (lf 116559775957036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 819754093060210740) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 6493974564656153624584) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 128657491050586) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026937276495052932) (lf 1144016568389795898) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 7453232280287582666764) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 59926672416811) (lf 8855419025868775440412) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 1080992560946430024) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 7453232285785140805654) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957683957892) (lf 112155286896651) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8855491090059883266088) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 909811795379175450) (lf 14698569923) (lf 14698569923)) (node (lf 2015448) (lf 7674755349754201849888) (lf 2015448) (lf 2015448))) (node (node (lf 1319071) (lf 123157382692916) (lf 1319071) (lf 1319071)) (node (lf 1532061) (lf 8855355988668131672116) (lf 1532061) (lf 1532061)) (node (lf 17114603679) (lf 7305658325498614562824) (lf 17114603679) (lf 17114603679)) (node (lf 3211553) (lf 7453340386469849055280) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 8412724206189379584058) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175112361) (lf 5903651739295679725588) (lf 16175112361) (lf 16175112361))) (node (node (lf 5435957261) (lf 12080734260) (lf 5435957261) (lf 5435957261)) (node (lf 11611185293) (lf 8486276985408123666472) (lf 11611185293) (lf 11611185293)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171728) (lf 7969903249436533407766) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 12148170901) (lf 8855274919476792344620) (lf 12148170901) (lf 12148170901)) (node (lf 118761551708308) (lf 855777395541000234) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162371) (lf 7231979450987862016036) (lf 3162371) (lf 3162371))) (node (node (lf 123156108132508) (lf 139650191573046) (lf 123156108132508) (lf 123156108132508)) (node (lf 140200551833759) (lf 9371972909123995729972) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556769360) (lf 8781505937789120135176) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260715) (lf 7305793463174249873470) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 8781623064364780814404) (lf 1106053)) (node (lf 29140078370853) (lf 16107044936) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 8265096208204882935862) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7305577262904345001996) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 8412535038512355262492) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979623499) (lf 1008922871206674504) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 8781370836397368541204) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 9371783751342576058408) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 8634103170363527299168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7674755346455666966554) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 8265123224305089069100) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 7010429355525432049672) (lf 16577650839) (lf 16577650839)) (node (lf 3326221) (lf 8781505954281794551846) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 131955623329876) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042021381) (lf 9371972910223507357750) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 6051252709085342334988) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 8412634117704157593628) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 1080983764853276744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 8781541973183208931348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10182981046450943836164) (lf 98960878764039) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 8265096200508301541416) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 855758703843328008) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7969786161343779700768) (lf 7986667575) (lf 7986667575))) (node (node (lf 720662262378037388) (lf 125355869110316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104751532957909018) (lf 8043618184630142189620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1558312547386998810) (lf 7674566185375712411656) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326231) (lf 7969849217236121141290) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 128657893703776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56629748359235) (lf 8855355991966666555450) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 7453277316283856453644) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3473791) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968260804) (lf 8486457149184428113996) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773485263) (lf 7453277321781414592534) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256632915856606773254) (lf 119856096297032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 7896017206044386557996) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 891800695404544032) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 6494001601647080685604) (lf 1007675) (lf 1007675))) (node (node (lf 12819095703) (lf 131953475846196) (lf 12819095703) (lf 12819095703)) (node (lf 102266662387868) (lf 8486457135990288580660) (lf 102266662387868) (lf 102266662387868)) (node (lf 17114554575) (lf 7453250292487068925960) (lf 17114554575) (lf 17114554575)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1384489) (lf 756690504137375772) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8855464078357723643962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7010456383720266088468) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 12483387450) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 7896017203845363302440) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8634103163766457532500) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792527724592) (lf 6493974574551758274586) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 50031738740763) (lf 117658213859356) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 963864884029227052) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 909823890007081008) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 8781505953182282924068) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 837769591081353270) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101272225) (lf 7969876220142187741192) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 8781532989073698357310) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 123158993305676) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 9371900852629469298742) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 8781316788803793485836) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 8855274910680699322396) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385855918090) (lf 1080980466318344264) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 7453232284685629177876) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 92368305455144) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 981877083783888936) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 8855473106447699329120) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 7305649331493499338784) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 128654135607336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986125593821334) (lf 8486511174787770613804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 7674512142180183867400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7969876236634862157862) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 9372026953419035902006) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 7010483400919983849484) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 6862972516324592599178) (lf 8412670146501176623132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1080987063388209224) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 7453178242589612261398) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 1026919680147488820) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 8855392010868080934952) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586627) (lf 666609718919331852) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 7674701306558673305632) (lf 2023607) (lf 2023607))) (node (node (lf 4228128799) (lf 139649520484396) (lf 4228128799) (lf 4228128799)) (node (lf 12550824107) (lf 954862082686779444) (lf 12550824107) (lf 12550824107)) (node (lf 14698504347) (lf 7231862342004387381256) (lf 14698504347) (lf 14698504347)) (node (lf 3277083) (lf 7453376411968333201450) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 128658162139236) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687948871) (lf 8412670162993851039802) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 7969849200743446724620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 10469212167) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 8855491083462813499420) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968211596) (lf 8634103159368411021388) (lf 114362968211596) (lf 114362968211596)) (node (lf 9372026984762366017742) (lf 8781505945485701529622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517546408279781031942) (lf 126452897726536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 6863008545114027376684) (lf 12550824083) (lf 12550824083)) (node (lf 102762974708232082422267924) (lf 972865488294707232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1720444884832141422) (lf 7453250307880231714852) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830175) (lf 116560447045686) (lf 6509830175) (lf 6509830175)) (node (lf 4228309039) (lf 8486466143189543338036) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465285902542) (lf 7453277314084833198088) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3211559) (lf 7453376415266868084784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79174032212100) (lf 3424613) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288670247) (lf 8412471988117571960860) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852103) (lf 8855491099955487916090) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288167125515646877738) (lf 7674539170375017906196) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715085) (lf 14228217940) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 8633886966795087544360) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 8855473099850629562452) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 7453205266386399789082) (lf 16174948529) (lf 16174948529))) (node (node (lf 85232590957989897477251082) (lf 126454307012636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309015) (lf 1053936877918814252) (lf 4228309015) (lf 4228309015)) (node (lf 14564384979) (lf 936853183950094398) (lf 14564384979) (lf 14564384979)) (node (lf 3482023) (lf 7453376408669798318116) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 516129) (lf 8486340043499488362550) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 7674755336560062316552) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 8781541996272953114686) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p38933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d601b809ea36744f43f651af89c6017c20691aea363017c8d7c48108c546ae8d580c6a35b211c28b50dfa1be031a8d5c79d227a01d28b1c05f007607ec8b182b28f471e8c06351a980be05628d3c679094146963cc80c6a347092412a48af918a22bc38a4b0587ba2c128d0c6ff0685467e02f827d007601c28cec41108dd466e078828105ee43aa8ccc6eb068543ae02f911510d61f94129800f000a43aa88ac05f0f121ed488a5109a212096240bc89b102d465e17591958dfe0cfa8c9c2c90675464608c81c101160ec41c3817b22fa463e88687bca1e7005406390f30ee5463643587f0a317075c1cd518981c614ba8c3c06903b2161c0b348239172208a417c819105d461637d8342a207440c063479b8f36031a8c0c05f01d246028c1c0cd0675460604d807322ff44f43c8517d8232055a155c3b1055545ee29e85b4a1a301ac8685179861a0fda8bbc08b0555202e462880aa2eb226c3f7517380ce012c0838080a2e30ab48b7c09b22db1fc44358794a2d70404175833aa2d3194c23a5167811e0404175912ca2cb29b41ee8a00a2c71fc400a886b0ef14586185826ca2bf033406c807ca1a30c2c8684865918a21928aed10d0fd91e863d080c6a2b7218443b88d890a323144284b5d874a2d728acc26307351d8e3978762a2af01248aac0fd20cd454e07f9100a2a313d4072514f86d208828a6c5010bc9452e0258082975703f45d550d5819a034c86a47eb818e43cc3f55149917a1fa28a3c04d212145162fa8598a28707f431d825aa283031c88490d8a27f22e43f047d18fa244f645c8784a26b018c1409134a2770184063910b02bd44e607d80c6901323444045137821a17ec0f947fd8fd61ff41965135807201c23c7c8bf0f1d1fee3fd832ca07f1c543ad903f115944ce3cc87e9018e05dc15951318ec6233e3ad903f119d44be819887aa1c71c54871887aa25b014c055512b8116018c0fe911d055a1f7c894c8bf0fd5442688487e0a24f018c88e51038f3222f43c64bab811e01240554add8d562b723bec6ab17551dee41780c70efa1e8a3b8c7dd0fca1dc43bd8781105a440a892c79d018d440e8818074a24722e441451218fba447288fc7e510d620b288ec1fd04a9446e0d781eaa233018401b80e921ad445e02590688eef0184079828b018e1e643ce87710eee1e043d8911580e2000c0ab5113809a41623fec8bf0ff901f6025807ca223025427780e4a21f442c0635107a20e031a886c8b90f61442e3d8910991721e72883c79f220b42140ab47ff8ef61ffa881c00708c5440604781af21a91eb645e87aca1ff018401d80f121af01c406390d70f0143f644d87bea1cf439c3ee50fb8382055a87cc8bd0fb943de033807ca1eb22fc3dd4825917a2092879c8bf0f3543c63b890ef8f9a079a86fd0df0f4106460488190a1db04740b247b38f66226c3f150eb82ae01c4874c7ad21cf22f43c050e5917e1e9a871c8d111594386024807ea0ef025483b50df84a643763bd87e4a1b7234c448c8c5112109263f280c70ef61e82120c241003a092205fc0c1017e43660fe82528ff7031c3fd90d7917a1e6286ac0510155434e035831721a307fc136408380ce020a867c06b062e07fc13748a78de21dfe3bf88a6a19b007c018823ea09f013c82750cb8a06135a0cac09103290fd627e85e887e70fd406f83f2a1931b2c3b650c78b4e1d3a862c20904161c8a861c0a509bd430621284de834305cc0d04801918a200285fc73308b615e285ec1db07ee038c2f350bb8e7e1d3a85cc203006542de2f887270a6a21c4429855ca16b1cc43b150b390a2231443750b18ea21d8a857c6af08b6406a458c8b10e2942b6291870090a722ec42950ab8e721db2854c12b0e45218e4688862a14f15e4852c84f10b7234442d50a3a1421c8a401c8bb10054286016802f0c35427e10783150581427618982bea1370c4416050998956135a298c7510ebe1bbc46788d11141149e29380d10a61425e393859f0a6a156a84ac01b005e112a171c20105c60afa849c5950b1e04ba848c0670536020a1b8c3710242051a829c41920a5423e04a84f7083212e2846c147005a0912845c7dd117a1fea844c4fd03b216542f04815917a2052843c10500fd421644d87b2a10711c4327c6450c9e1c8a840c1cf20d61d0c2f2507f81ae0374019507d8d3641ee392862b040b1d6c43f88bb118d080e10182050e4541e603684f708dd41de27c84b8a0eb0414839c1cb03d541c628080e4a0df048c2a9506d89e641ae0e785e0a0d30414833c06700fd07d608e814883df07d406681eea0cb1ce43a750638bf24186279852ea0bf19d482ec73b0e9d416e0338107052e020282cc0670536020282bc10b0681415618786e6a0a7025427b84b0a08f02542099046a0a313c42f1c06d082211c22efc5e301c2177a827c06702120202826c1cf0bf213cc2f2504b80ce13c4238504980ce042403f5047899e13bc258504589e211ba821c755092e1a5c820c5b30eb6218c81fc8d1118140f610382be90fb231443e503b8eaa1a9481cc2d9206f1d6c3fb88a9119140d632f9028a06723444675031825a063a817c5450a8e00ca816c69f064e1bda815c757069a0f6c1da5029840e0c4413a50278eaa14f42d950258b42142c80f50238d3a1322810c3270d3e0b6280fc45b0919) (ReplayFast.packedGroup 6 0x2306465875a916f230c3ad48b591821d6a459c8c90eb522b6463875a8e2b22dc38a4821916a1c523e5c8b30e291de64568714881f208420741c78f96071a00ac77900291dd63ba80148ee71dcc00a476f8ede00528b0c063239543ee08c806121f544d60dd9220a26703f488ec04921ed43862789168a1b301ac8b050c78eaa45ea3b1c7510ec5427e39e90c6a13b024c84f509b8126426a843c09321390dc602b837085c7024c171504580da4112831c10d20c512c604a84b08167023c05940af811e02ba81ac06b206909b6035826c8967025425944b7812a12da13ac06b04e909c6035827084df01ac137427380d609ca163c093058d0afe04982be8583024c16042c381260b0a81ec09320790b1604982c488e301b4238416580d205920b5c06902d505b6034816c810b019c04240ad811e02b2055c08f015502c604780b082d301a40b4416780d2059a818c0912061063e048818e831b02440c641938122064a239c06d08e511d6036847488df01b42375079883241e2814c10922251fa602790688fbb01ac81447b1835e47a23d3c31b22a11e163d887850f4e3e4a3dcc28101ee06ec0fe808905ee018c08b8199007244d43c088bd0ede1ee43ee87e9002a421c91047a79f9e48247da81fd1e1a02247e782f7244a3aac3d38e5d01da0b3401f819d22e1293e09b8539207d1e9e9128eab1e1a1f3c6f480391f9e03cc08b81cb1f6a07f404482f700c601a40b2816b005a006c094812723d2065c2e090d90186165c39191350f021e0c45e88bf0fd244cc3d382ad149e04d416482cb0c160d8c1238f72a1b300e414080f3022e07f404482f700c635f46bd91350f0222f43b787b90fba1fa400a817b210f05f488e90d9055a181c29f83b30e6a0b3c81f47cf81fe01a487047858f62421c3e792230f0a44048b7920301120be41d881fd0566485414091c0a43b399c2c58e62a42b0be46da92151b1d45be04482f91f0a37447948e4f076203cc0cd8037059a45ba3c2d1ed244a0be4045921d1cfa3c146d68e3303fa0b3415687ed11721e1490d521d8116489417c81c30762489c0fe82b30fda22e490e52299b3a06746c752278116393c74f82cd022e067415787bf02f548960e590ed80d243b23e7d0870f9e488e7848f8b0fc33ebc04483b1060607f43f052218112045c0cc817a8f9f1f3c8f652198c2e00ca3fbc8a90fed1f3e84392190f9e44040fe808b05f20ec43f0c2b30fda22e43f0521f880236d290cd2190f61487617c87e18fc2018c1be91eb21b1486e0799134a433072c90bc1b323d303fc0f5519d81fe023c17780aaa10f1ec48438f09233a3e2a8dcc069039605928cecfaf060607f48f48069039641d40b28197022647e2843c7b1237246748439202a33b421c8ce521581da0b340cd87f0a427044c08e91f9242348440cd81991c314846722819d1d211fc604583b105661fc4435879523f2000c04d520f808208828ced10103fa022c03182f907620acc3f688b90fc20df48ce51c18fda22e43f0806305f24702906c2ad0fe221ac3ca91cf0135482e16682cb1c9547e604581c3076247e40bd51b9a10e1f3e2008f288f77022c3e987cf113622fc3f787bb2371421e03481cb02ca006c843516fa2de0aba843c069210d1ec63d88f931f9e3c347da91051db548262018f3ca20b04640e082f700c60e0413f90d9220a1f8a903c2c922a51ec61fe8f091f163ebc76b808907620c0c0fe82b30fda22e43d8917ca40b445c74f520388023cba3f2d2031d7e0e1c0e282f90fca44062008efe8fcb07f4045806301fa09fc86c87e50fc221ac45c87b50fda055c15681150592440473e520383fa022c17c83b105661fb445c87e100c60be489c919d84fe43628bec1c300c60e1c8be506d8bf241b2890c0f300e200f47f88079011e0b2405784d5200212042458ff9200601b427e8585233911de031919d08ee1e0431b88bd22414676038803d233a3fc2900c021005e11c2896c08b011e0acc15781fb059244b47ac41ed839e17dc0f651ff8bee07ba8fec06d08ed47ee0e785e8a3e70a048f951f98f7e0aca8fbc5e50bce45d62a485c08f7f45d43df51f587fa3e2a8f9c0f321d547ae13f91eaa3e307048f7c38121d547b61fe8faea3d70a0c6ef51e987fa0ffc79a513986fa0dfc767483f903220fa878c8bd0f711e6607b808d227217b48788798a3cf04540ab51e5805e11428f1c09103aa47628f0c02f0036113a8efc04d20b547760e580e48fd71fac159510b809e41222d8c5b1207d1e7e031910a818f1e7c063513989c644e28c8c0632321476e08784f101c94766087910389e6039204fd103013d2a461f08a9081030a74040407f80d201fa8eac0e5003201fa3cec05f018e017c3cc879d117a22e43c087b100e247540ab51d78dda145a8eac27706ee09b28e9c08b2275474641287808ef7017c046877b235d473e0cb81eaa2d301ac8b451cd8ad605228d3c40d234d442688480c6a3970bf486c51c9904e20ee45f883aa38f024c18480e4896b025425a510b86fa096a5a8c33701c92d3e063910b02b120a606387990f3a22f445c8781105201cc00384608973025425c4b4d969a2d3c35a8b50a38b01ac18580e4a37b070c04491bca38717ac28c51c186fa43628dfc38721d546f608c91bb870e44ea8dcc2b3001e05ea8dbc6a919a1)) (q (ReplayFast.packedGroup 6 0xddc0e683d1079a0fc418d868d05360e9457f40bf8a1202fc02887fd22aa36d23fec1cd0f6103f69048da6817f0dc40fe850923ea36d407e8049017e1ac416590591e411ac617a87fd055902fe07e808f24562eac1e783d324460c9c03381fd00c60bd404588a9055a1ac43f6918d0f4244fc05f837707e61dac3468b5ca4573a443f082ef1e411ac627086b101ca0c6c7a952278d36225a911c1d72443482476251f5a3ea36743f091011b85487e3b5831b07f1485616481b3175548261c09203a2c21ecc87d51f986360fc28fac0ff23db012483351e790c220828edc11903761e443c6910d21e2055c0bd91cb86ee47061d783f0a37b218c2d951b589aa02ba8d9c48b09023ea47d091b18ad618cc208844ea35307ec01d912b855a46cc038437186e244aa8d3c04103f645b604d916d055944ae2018f289aeb0b240cb8baa86e30bd42848d751c9e0b340768371225609dc08291811d3e067401f809b0f1a452415681fb1eb2466e02690f686e3393c07682cd23363d641b88e9f033a00fc04d8791227a23440388dd091a3013483443719c9e445c6e8803723363d6407682cd039a0bd48d480c90196033c0868fa711a23b3c08e922502ce0e548d3811d00ae0dc40f781f50a82169410187230ada105c01948d1806e07044688d7709ce0ddc7d5876b07f146a601b81eb234f065c8d2c09b0f22468e89e8070a33703b416682f5008207ec15687ed231a44f488687d90f2a088404d8197074a43ec0388ecf20ea3742895c28b1ba13f3e20b84150e4535de03890e921f535d68ab8dd1051614240e68d7522023d626bac7e10f623a7a3f0c2f5059601143c2c1fb06d20ab411087d90fd914263c283772256018c28487e11f9e3c247d78d751aee395c17f83b1038602240fe82b30fda1fbc894913f102e096c1f2872d23363cd40cd80eb0fe21e6c16a86b9233b233c3af519b9f9e07f48bd8ea505fe0ec41bb82b30fda44fc129827723d64606082804b21ed45ee0ce911ea2e32304898c8750bdd1f863f09130a2c7072c0cb819d1d4204748b1516f908a23028b4c19720e91f8689582f70a121e141bb81fd0fc238cc166916905591f860fe82f70fc245a63f6913f04fe094a3f2d13f22c11f8615982ad07620b3472e4509a2561f942848fcf0fc23c22284c509226347b47da51219ebe440602981b3233935f6164823e8f73486c3d88ea08a1344ac17b87e500c61e141bb808b03fa44c48808de91af635f47868f3d050203cc45c81bb0f72458476d8eab0fbe1f8c86e91290fa61e243d082ad05963dcc164805122d2065c079912100f2079c0818509200144068808281243d44060fe82f706ee45843ef912905660ec48805169823a43548b1c3712287059c3a5839aa26307f417b8377226237a414091610fbe43748948789055a0b248a9921b1d5544c61bb91eb03fa0bdc8b087df21ba44a43c482b3055a0ec41648dad22a6486c73e511f822e23323f2c04922561e141bb87e51f9e3c247d782ff076207f415987ed227e094c13b808287330e6438d83a08fcb1f941fe8fb4a20b447c23145598ab227223f2c04901fa01fc89587e51db64414786512ba3ea3e4a890c05f22411e76035879c8fe30bfc3f8409f810e027a88cc063234544260319108a1ff1d44898508380da420a85ac04b20cd423604591628ef713a43bd477180ca1dc2811c1bd21fd23460439118919b0bfc8fc42ab81160aaa465c08d234d232618191bc918f01948a148c5810e4602461c057211922fe0de91e6810301b404048bd80da476a45dc1bd235122e60de919a916f13948d848b1810e46d2454c2fd2255227e3a890b480eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c467f8ea619fa33ec7530cf919ee3a9867a8b6f1d542db45b38eaa16ca313c7250c4d18a6392862882f702240bd425380c6094a050c08701410ac604582b0855b022c156417d811205f20c1c08903051196032846488c70194231409b810e026a24ec08d09391186032846088d30194234446780ca119a0bfc08902fd095e031825684b7018c12d425580c6095212cc06304b1057e030815e82b301840ac415b80c2056a0aec06102b9055e03081568937023424d449f811a127a04ec08701392276287902286d71ca41b5455f8e4e157a2b1c7270ac5158639385608abb1c9c2ae42b381160aca250c08d09411d7e3a8875e876b1d5c1da45b98eaa16e22dac7550b690ee63ab83b8876f1d5c1db455b8e4e156a3b0c7510ec10abe04582ae830302240c0462b8e4a18aa311c7250c451896392862480fb01a403e489b917622c2445c8bb1115217e45d885e906722ec419487f917621fa44bc8c5116d210646288408f8723143e1477591721dd23ecc8b90fb11ea645c87a890ef22f48d2476f917a1dba41cc8bd112d207e45e8838838f207c0e3481d903e2072409c81f1025201640f88048ff3207c3fc47c9903e1f2243ac87710e921a643b886890c321dc430485790ee215a422c877108920de43b88368f8f21dc3e3440f9152103a44ac8a911292236454888c908722a44214835915220d2440c8a911011de64688778911f2344447488791a2221a40cc819113d213640c884c90d721ac44e47db90d61f6a403c89b100d1f4e44d87d28ee722fc3b947d7917e1f5a3adc8cd0eb5) (q (ReplayFast.packedGroup 6 0x486e13f8dd7006e01c43c190e50f1e1e0487c882505ee47c4769922d04a607dc009800f03f23d7c90d8ea1023a059c8c385750b2a3f1c7df848308c1486e6eb8037033a04d404d8363059208fc123866f0c66418c90d8fbb1f8a121c50a506d80c60bdc044827f1bae00dc038878110ee138487c90f123e23b4c0e6922d04a609640078637249a059c017811d23fa3a847df819d09ca05f47e285af20d9493631b84e10b2a3efc27284ed1f8a3f2437c9254a45b375c01b80710f0643941bb8165244a044c750819d23d30e9409a47b1802a0dc478390690f6214223dcc4fd2459103e20787ca8f63073417b827f1bae47c47698069011e03fc8388fc90f721ec48f487810f063a840cb90f921ca045c01c8135074a096431b863b23623efa838c31b20e146c627e91b0a447182c34751698112018c01a805100a601540388ea11ebe3eec3c1811703f20da487287d70ee604e42158222a0d3005478391691ca241a401a804b009a3a847af8117033a0b5c8fcc369013604d43d48790a2d304142848371002a09fc78382f700921f848b481c100fd45a60e687b11d42045c024916904a607e48488f5ea2d304143f1908502ae01fa3f0c049020a0e0403fc07f1da500561b881fd05ee1f8416682ad0fda44fc89e80ed012e005413f916108060ddc1c08eff1d7e489473e91f9007e36b48b4924c8fc3100c00a8e331dfe0dc428481cd0f6239f413f87e122023c0a8d8c59508e93bbe7638ee31dce46c477747d180a2488a2f6c48b0bda01e43e881e6a4af13f423752558ed648c2929d10d24a30e0487d51a785a2469a8b6c03701d245b2927c34b07694836375867488bf07f403180710f021eb487c88770ede22ec89384e1080e15d422f920ca49b0b348b643719e0a0dc47c2524b8b2a11ba924c10305fa07f40318035007a3f6426a80af05920ab445487ed225218dc89e879b20a201e422c8fdea48b00e407881bb01120bf40388781248a033c8e6524789e214a291ad23509ca01b47ef524581ea0bf403180710f02473443b80db2469490e40488b4a47b122c91e524188221614237523f8062113291bc8770f461e044179236a47b482c03c523b891601e291cc203048548de03a800708c148d60ed84e109ce48ce072831b1fd143be43b90eea35b21dc8d6471590261c52918c31b0dcd48be0168246802b100c00a521d8ed6380290dc68f0c161864123401586e209fc00a512b882247f26add0291c950b3e16480ae802b0dc40fe82f5002a03cc1678d5b1c8a0b3401b912a9ab70b3c00a83710a12356c067810d039a03cc0fe82f5243648743c090f92292094c1568377059a489482c521d80e201e401b90591cca04742458481243a059a90dc1cd05ea47e4905c781239b07f48e651f981e6486c03880371c31356e167801506e214246ad81fd039a482c07991f91c96015c82c9225023a0e541c6837702ce458486e878900e201e401e8e611f9e48bc73385830ad61c8c318844ea45f122c2418e651cc613c42c89082a45b16548fe520d8c6e47f47314d5b8a120734167801506e207f49058e191ab60ddc8b090dd0f12486a905c0f305ea022c16680372419356e28481cd03d60f3c1e983f106361a344f583a513a9293e08e9186859f482c00a80f306e214248fc8f21059e482476281d7149e356a8e6d0f922923d4612991cb0565293e0818f4f023a014c0b2837722c243743c4807100f2293c01e848b014a3d1c8e68f509ab74824762811d23f23c8407982f51ab548ae1649223836a02aa6adc1d700d2014c04781fd02ca059c1bb8395071a45843ef90dd22521e24156807100f20b2401e80af1e8e13547e78f4f0066122c24082031ea216047a54d598ed617a2527c07100f200f42458f471ea218cc2b584528f7f05ec3df82b2859f482c00a91f91e42014c6ad8d5901e60dc40fe806305ea022c2848e91022e486c01c87810f0643e48a4876f21ca094c89382ad0566181c1bb873505920b3c1d98a4f075e065c0b880ab10ee033c066810307f63d3c273876b1ea5482e9058508a42f080c123520fa27a01d2905c1cd242d47e607982f5059646a23f2c76b07ed05663f287ec81fb17ac0f9401586e2005407380ed01fa39146c78159009a01fc82c51f58812118a0acc0ed03fa0bd49058e4b055a1fb489f825306ee41643f092251c3103f600a80fb06e2142407e8db51e9e05643fed0291e4105660fe82f505960ab43f6913f04a60ddc90487e11d8a1ff474840fd86e2056488080fca2ab1af470040fd83fa0bd46e182cb055a1fb489f825306ee45546ce922501f945563f08dc2a1db038c1f84159809202fe0739066802b0dc40fe82f50a1202fc00a8e45059a0ab43f6918d227e1e54129837702b2482476287fd83ae43b20acce4524222bfc748401583fa018c17a808b0ffa363c16688a9055a18dc3f6918d221a44fc3ca825306ee45549128da7038204640ac87a10aea117c2708df923fa101c2088015008637ca8aacd8f24522bfc6ce49bb903a1d6a3fec1050ffa444c4dd5059a41238925aec03f033a026a4ddc1fd05ea482c15687ed227e094c1bb8b5d039a26ec1e791f90d192d760fe920b0d6241d40fe82f5064e0ab43f687d9227e094c90483a51d8e483c71247fd8ffa0bc257fc03f01351ff60fe82f505920ab43f6913f04a6) (ReplayFast.packedGroup 6 0x42060cb819b1e523e4e0858dde855f0ac46e884271c9e03a401b8f851e0a00547c982ff0762070c15791a71cae3e2c3dd8f590f1a1e0413b809b013a01cc16484bb225a3a7c8a08fa72102043c79481e70bd60cec0718528a1030ac46e88f851f260bfc2138e4f01d20abc8d38f59006e3c1472b878100e63e2c13b878d013a026c164912d1d3e06c4840514180ae121c8d98f9aa10300540858f051f0a109c72782b11ba200dc7c982af01d23e2c13b8e570f1a026c1649081067544b672b87a5022e45ec09a813703ee0d8c216823f00b63e6a157cf051f0a0ac46e884271c9e03a401b8015032e066c794810b055e01c413b82891eb24204846c2e9067542060858d7d81be07aa157c19b1e52042c7c981c307620bfc074805f01121e04878914910ee0acc157800f03f60b240c18f590b5e35f47d4c299067535f6270830f1f56139c7d385f9209a42043b644278562374400a842704ee35f4186828922d63d626becd7d1e520ffc7c94d7d83660ac46e88427002a459c1448f58884f0054080808f056237447828f85084e3ca40788d7d1f163e4c1868fa9007600e47ac8e9f036a459a7d4c0f10376017c04480710f0244f43d690f11f523b3c08c90fb02f60ddc1d78fe783b60fc27d4c06903ae03942709125060241c47d54f8b9cae1e040388003000a233272bc3b105fe43c48a48ea5001e0aca6bec101032e066474f80510f630bb40554427802a040404782b11ba23e147828e57084e3e4c18681cd22023d6401d87b1017203d47d388bd1f4235f40d78fe71d3d35f601d81fb00be07c42fd8fa9090601dc3c08d7d22923a7c90382ac8f6301c43c190e51bbe06bc74f81170f61109e6e88427035e3a7c08b8039119a3a940fb81fb0f7a3d643d4805305d604d41b18299047d3a961d881c302f5395e00a810105623e147828197084e3e4c6efc1cd03d535f63c187d721ca1e04044811706d21dbc110822302720b242158d7c884f37448b38f590076040417f83b1225a1fb489e80771bbe44b43f687d9007607ec08b83690f0a423411182c9084e35f605580551f350ac600a8f85020e0ac472b8e4f1e0a35f4794819b07fe3e4c1868f8b1d4944763c887a9075604d27c5c0eb04ee469c18091851f5535f67278277020e3e148c08e9f022e06746be8f93061a0d0c7c590911eb13e2e7c580ef0dfe3e9a6bec19d007e045c17f83b1038645ec0bd81f703f61ef43e08f590f5246340268135055e0d8c6be4e57856209dc00a87ab820e4472158cf850562395c00a8f291c9e03ac782819b020e477c7ac91a70f5642d474f4e579cae00527f4c1b517553f9e3c282c90dfe0d027f2c30d03b647623d5c1fb022e01141b487e10f4a1eac87887db226a0a8c1104f09861a3c227efc1db20e1142637386e50c221a3a158c0151f0a142472b82b11c9d3ebe01f925a8d8f1b1c0724f8b807e0b448fc42b1839a0c3408391df03d63d640cb804105a20ac405c87851d3e3da614e918085630b4402081fb234e026c180878d1f56452415883af0fc93cd62ba81669e130a5c8b54ed7a42a1e1272bc10723d914267c28f05002a3e4c2848e4f1cae3a968ef8f589caf07ec8bd92048a133e147828f93002a477c7ac85091bbf3a7c6bac2ed22a514260fd82ff022e01144668d750f09010e40c87e6802b005478480891f5e3e2c17e80630a12010c6ef91eb24123b5c0eb8f691e6a06ec0788ea51cae00dc0cd80710f021e0c3c388770f1e1f4c8e684e1013a079c06784bb0bd614142948fe49d4b03c40dd81d701120bf4031808f1fbe040c7f292451d4a04740b2816706ee486c8a04fdf811e03c40dd81d700d2022417e80631fce3f7c91988770f0201c403c924909023f927f3c08f01e206ec04482fd00c63f9c7f2924900e21e0492a88769fcf03c40dd81d701120bf40319245246a3a943d08877023a43743c0916100f20ddc245816d0b163f9a7ecc11d02d93da67d792091dae3da407380e91cae075c0d981ea9ed307f404482fd00c63fa472b803700e21e043c190f922921e3c8729161055a0ddc16892251ed23a9408b819d0ede04dc04e84070aaa12ec2148fd924bb016c2254fe983ae01a404780ff24ba18dc83891b11fd218ec7ef525d85fa22a489382c921ba454c3c48ea524b300e4038525585fa030c924807123621e0431b90f9224d1e9e0eb80690f4d42460268082808700540218f351f5e424407380eb23da395a919c4e109da48ca848cf8b1e123cd417e91571cae066c92a91a721223da2836c167005e11ba021c0151f160414021827704f6466c7b44043820a00547d78f8b05fa49648368e5701de3f948858fd90086445c8338ea5009a3da492dc2d10f09496600a8faf1f163c2408282fd20da395c8339255809601347528f69033a469a90dc4e50b2a3f7a836c0151f5e3e2c78492090f9e3b5a3f0c0450f630da409a43719f9e113a03fd1b90036419a00ac01500fe100c79742cf89aa0b3a076d243076901fe1b8801504fe3c1c17b87b101ce03ec07680f31f8a39446eb80490fc201fc87d87b521ba094c0fc9069a0523d7a3d8c509039a0dc400a8f0720d21ec4728906d0186486a926c50124a948b6208846ea43709fc6eb803700e21e0487c882505ee47c4769921b0036059c0b291870aea16541bb8fc71f7e094c241801308c1)))) (q (q (ReplayFast.packedGroup 6 0x473c8d382af1d8e0a5c8c0833b1cda0b2457f41af835e416c8b69081035e45b472281bb03ae019c18687e523b7395c01381d7061a0bf40fe816511c6244c1bb91610fbe44a415682c906823d448d9c6c50d1945b60eb8067061a0bf40fe808b00c6023c07284e1236609dc8b681bb23731e848c69193055946ce03381d7061a023c07284e105fa46cc0dd907109fa3d4c7a5863b1152449c16487e710321aec375829d067d46ce03381d7061a42260478e56a0b7416c82c908184f6477c725505b8f9e416c8448f09210142260478067061a076c844516d9e12450613d8f20a1130bf4045806301ca13849299124a10309ec763505b811e1f3c033830d03b6395a7d5c2ed0681395e07284e10f751f3e0dd81c11d8906be033830d039a06bc83a91df03e61f3c7258f5104f6395c7d3c5cd01c93d461e783f69caf0a7447447bb85fa07f40458063224a1e8489f918d1ea106be0e6830d05fa377c0cb82af1c4a06bc8808e6d1d8e045c13d87e1239a1e92157c1cd061a0bf40fe81c102321efc1d783f106ee480c87d82770f5e0cec89482c9055905fe07e82fd03fa022c031801502fe041c080810b021e36b46f48db51b1e109c6ff83b103361eec3df82b31cae079c00191290f1a1e6c282809c82ff03f400a817f1e1a36b41578d3b87fe3bfa45fc2fd03fa018c45f8045022a1ebc3da90e52252437409a82ad042e4582157c2fd055e065c3f88e33234e34e68ef8f028fe301240d78e7d06fa020c8ef82771e0645841b487d98fc6201c1d642af85fa07f435c8e3323be3c0c16882ae8d730bf40fe916717563c0c16482af84f60ab41be815882ff03f417e81fd002a0abc35c84270f261f6469c8d3b1bd20ec446687f10566046c16a87ef21fa22d48de817e8fb30bf48d38fa705fa469c8ef83ff1e411e4e04b82fd03fa065c0cd92111b6a3cf402583b105661fb488687d922fa3b14909807d23be051c13b8f2106c6010416882208d730bf40fe808b00c63e843c98de90762070c8bd87f123220acc6ce82c91b4e1fb43f79129244a44fc40b879b06ee096c1f291610d7209dc700830f06751e4e17e91a70f263e9e8ef8f728f270bf40fe83b1119a45ec8c882b302261fb489f87932372477c1bb8e9d22c209dc8c04fa185fa07f40cb819d1f3637a41d882b30fda44348be90731b4d3e6e7cd8eab230209dc90490751db53e6e17e81fd07620acc3f6910d227e45f483a87939cda460413b913922c10abe07e82fd03fa022c0318015055e1e4c2138f9b1bd2363c6da83b12322023c3dd82b31b4e079c3f7912900d217ac87e879b02fe13842d781d9211203946fc830f09da38027cdcf9b1cba0ffc7224f9b802a01247acc29d21ed3ca61ff8e909ba30ffc7624793855e03f40fe87931bd2363c4669191022e369c6ce81cb22351e4e15780fd05fa07f43c98e5d076223348c882b30226045c71287ed2372386403e913f06ee37423c9c1b30f253c169048ecf84ee43da74fc1170f521f8482d8f729ad70bf40fe83b105661fb489f8d6b0105374613b9160855f0abc6e88e4f9bd20ffc6da4dd1a3da1f926b6c1fd05fa0ab43f6913f1ad709dc462c37d22c10abe157819701fa0bf40fe808b00c61e4c6f48d8f0762070c04782b30fda44a4886879b22fa13846d3806923b91e4e07e82fd03fa00543c98e5d07620acc3f6910d22fa41d4712479385fa07f48b38bab05920ab43f6910d227e41d4158917d22723b1c13d91608563494476d42af832e03f400a82af0f26363c17682b08f271e4c3f2d0b524211e4e0cb8792884f070c0dd8f3c8563065c5d580ab1b6a01440cc8d9c855f037c17e81fd00c607c42fc8015061e022c15784270f2637a41588e008f272eac024832f21ed0abe00a8e6505da0aba213c08b1cba39a4158c3b10386139c3f542af9bfe2eac73240fd802a35ac7828d6d1f0a0ac46e884271c9e00dc07482af061a420407e8f2903761e4c1808fab1d3e03440878fa71d9e01cc462878105aa0a8c87887e49d9f121c2408f9b1f42104432584709d3f0c047d581bb01d200dc6b68d6b240a1e043c190f10f1e026c16a82a30fcb05ec0bf88b5023646f23c9c0151e0a3e141588dd1084e393c15780fd1e5206ec840830d01d200dc02f8089234e3d643c980cd021e3e9c3f280730f021e0c3c388770f1e1f4c04e850503cd1f96074803700be450424384811d3e3e6c7d0811700b618cc20887e5089a1e3425d809c8f273e1400a8f05056237442138e4f055e420407480fd1e5206ec01b805f01121e4c3c087830f0e21dc3c787d309c202740f384bb0bd614142948fa68f2706ec840830d01d200dc02f808900e2481413b8fab06760b248b6809b001e1e343c990f110ee1f4c0be84ed03ce16bc7d085eb03b642248ed8ece81fb00547828f85056237442138e4f055e420418680e9006e042c0e691f9236603141808fab240a1e0c3c5878f109a026c16482d106823d6437586fd1f4e450407e8518a36700547c282b1084e393c8d982aea3f3042c7828dd121020c3407480371d3e045c8d980c106023eac8fc920580e209dc8c251b39e0a46cc6e847e5a1e2022443b817b09ce0ebc3f28faaa3f31e043c190f10f1e05ec151809aa367042c840830d01d200dc8d38f5923661e0c3c7809b23d70b247d451b3821601c4896c2772119) (ReplayFast.packedGroup 6 0x3c0c14c916a884f0bf4045806321f221dc8b084e107021f3475f41758506109c0dd81b9061a0bf40fe808b00c6116422f87cf1c8a00dc038878121f245248b0912705660ddc31b83af02ea0fec3b7876b080e3d4c31d87b91e95117e2828459884e07040dc830d05fa023c22c845f239a1e040388079006a00f401c845d00d23f9423b8101011e0c34240848b0a5a1f3488084fd1efd14b67778e6c88ef44047c0445f8202023c0dd80c303720c3417e87cf00d21f348388fe509fa3d4c7a78f4b0c7612043b8912688b306e418682fd2416467a213c283084e0c3417e852d08b20334087847708be00dc01c8e651c3248f408e91871ccd117e17e845e88ef0bf482c803708bf482c038445983fa0bf422c82ad05920c3423b878108be075c8e6445f8592117c7d48fa688ef01c423b803d006e00e47308e19053218cc1b982408a5b109c282c30d05fa042c0e691cd0f0201c401b803920b2447470c445f85fa022c01d82d11c4a391408c845e88ef467c03880371c95109e2138283061a023c08082fd00c6022c282878110ee13843e681fd22920ab416482b3075e43e43d6916106ee1f44296847715fd14b6186852d07e11f468f88ec48f9b01a40eb80e48a5b06d486a45058506467c080830d0a5a45ac04785048a5b0a64080808f061a14167d3806903ae395a213c30d05fa07342828781239a09f42134505839a0404047830d233e109c3dd84e101ca01a422ed1011f4d109e08082fd03fa022c031827722d60cec1a182c90dfe1bec1568f8121123e0a207c5f903e505c60bf817101fa103c78682831c6600dc038878121f22312207cf0d1a763c3417e81fd05060df48b087df21ba44a43c482ad00e20b2401c91531cf905c60bf80fd002a05c4080810b021e109c2078e5d1e7a40040cd8283241211dc2f68edb1d56293c801440f884e0bf40fe83b105660a0c22c417182fe03f4141817083cf392c8bd8e9c835f07640b2417182fe03f417e81fd0116018c00a87cd03ce070c21381af1cba00dc03887810f0643e48a4878f21ca458415982ad06ee05c40ba82d1244a02743b78f731d5612ec20381370aaa10a492e8ff0835f070c21382fd03fa06bc8a98eab022e00e403887810f06452487282b302e21f848808f7283cf005407e817f0f9a0bf40fe808b00c6117422c82b30eae0ec41d98d7b1cba00dc03887810f061e1c87c88770f1e43943e99161224e13841bb8735081e3aac9128f3d033602740f384bb0bd6141480086ff0a59103e878840e88b30bf404580630fda44a489e913f0f3601c403c912709c200f401b84590c6e39842f18e6288bb005407e817f0f9a0bf43f281af08ba3cf423b87d11d5511de08b8039033201c43c0878321f243948f4916088bb01a417e81fd0116018c8a98eab022e00e4038878121f221dc3b7912709c2101c22e8ff90b2a11da3f2c2fd03fa022c03183b11f160acc0cb87ed2252459c89e913f0f36467c0388079224e138401e84590c6e3dec2f18f7e881f045c0ce876f02fa027409b860708ba14fc214840e8f9b0bf40fe87e51db60ec47c582b3032e1fb489e919f00e23b1c01b87cc8fcb0bf48f847cda2ce38920d7c2c905d646a47b9417f81fa00540bf81af1b5a1f943e68ebf03ae041c18682fd03fa0a7419d82c9055a1fb489f916106ee0f341f847cd8f9a1f9613d8d388f9b041c17e81fd0fca06e406187cd061a1f7c3f3912910320acc15683af05920fdc1a0875d0ed61bac35e8f1a8fcb041c033830d05fa07f41c091610fbe44a415682c906760a5c0ed8f031cae0b440478e328f9b0e048b041af861a0bf40fe808b00c606bc06680d1020e0404085810f1b1e36d46ff819b03761f946d387cd04ee42043cd87a1225221ac15982ad075e0b241fb833d0eba1bac37d9154a103139c2728e011bf2192c37d876b20a91f360dd82fd239a1eec3e684e709ca079c7008df90bd616543b585e68fcb06ec18682fd03fa022c03181190f7e0ebc1f883f706ee43ec84280c709ce48720d7c30d05fa07f40458063035e42046da81bb0fca09dc19d834305921bec37f82ad1c0237fc844d12909ce1e6a3f2c1af210236d40dd87e51b4e075c034830d2112363c0cd91daa11306ec8445081835e0bf43f28da703ae01a41868f052102363c8d38dc3225a06bc17e87e51b4e3c1403481d72102363c8d38dc3061a0a641a186fb0d1a267a88ec1d7036207aa840c30d05fa023c88080e51b86138413d907109fa38046fc863b1152449c16487e70682206437586ba9e0b075c8e747e5861a0bf40fe808b00c6070492892090f5e421413b9129018e0ab4164833f0df61bfc70084e71bfd06be18682fd035e1f947829081234e45b413b807d05fa469c8ef82771d3a045c01f911d2326026a8b6d1df1e4206ec0eb8067061a476a840c1d7012e0c3417e81fd032e066c908804b023a01f413b8297028e3c841b1804105a247343ea82209e0b076c3f282fd1e0a469c840827700ce45b48dcc01921ed45b63e7830d05fa07f4045806301ca13848dc5081a3be3e9e9048ec69e0b025c0cd92111d8a012c78247e5861a07343f2907503e63e9c7a8505b87aa0cea7d3c067061a3e9c5aec01920cd1f9618682fd03fa1f9413b918106760b2415687ed231a44343ca8b5d15ff494473647e5839a0c3417e91cd0f1a)) (q (ReplayFast.packedGroup 6 0x1f604d80fd002a01f418680a103ce02fc6c780ef1bfe04dc05081e7017e039c6c780eb1b6a07340778dff061a07f49048da7244a0ddc0f591611ea244fc3ae81e0817f012c05f42af8a8215b20f3c0a1061a039c0b882af03ce09ec6ff8dc301f244046da42af80a2023c18680e72412369c0eb82af1b6a03e46ff87a7117a38046fc82d38c7648ac45442af83ae446a0c0c0e71d9d05c61768fe881430c340fe80b7017205c40508d9d2452363c08b80ef01d61efc6ff8db5075e07341f883f706ee1d740f0913f22c204de13b845e814307f405a80b70172018c05092110bda045c3df8757076604dc8ef818101d63514725804502ea1e143d282d321e243e43b7817d22c2449c29f87350c0e40fa0c0ce451f5e3c8209bc137030203ac13d8d5a830309ec3fe4137826e03ac07c8e64826f39140778f4e81430c340fe80bb0172039c0e680a120ea477c7a8875d07aa0f3c82b833b07e21bac13b837722c21f7c3f3912910320ab435e81371cd20b447c141378d8a1b3448987cc81430c340fe80b50172039c031818104ee0cec16482ad0fda46343d4910d0f2a2bfc08b842701de067401f82af026e1dd40508eed0852413c7714427a4a238920c0c1cd0172039c82c91cf055e39b47d791df1d8d05c618680b901ce023c0b88d9d030236d407c8dff03ce48246d382eb80d23f920f3c27704f6465c6e141e1817602e407387ed11320ab416483410dd61bf48aa4181861a07348808dc304f6473490487a51b4e3c140ba40af80920c34057851d068105c602480e71eb101f604d80fd02e207840c081e70f6201f46c780eb1b69079e0c0817101360bac727407d83fa02e407383b123220acc3f6913f118a09dc03e8dd0830305c400a80fd013602e47b48de90302109c1d8811d039648940b3874b07360d3c1ab83ab138507860b8813101fa026c05c80e7002a079c3c9852d03c23912296c01501fa026c05c8171032e459c1758dc304f6109a175c0e700a2419a0f3c1971f423e6c6c782eb084d05c607e81fd013602d405c80e7002a05c40f3852d0f9e1f447558f3d022e03e480091df1ee609ec02481fd00c601143c287e105921e9405790f90ede135489384071fe218dc82584091ff11f460fe88cd022e3ca23e7c5ed022e23343d8ce5d01d63cf22f6ce9101d63862296c0fd03fa005404d80e7017205c40f385ed23be1ec42968117119a09ec7b947b18f1e3aac72e8faf1ee51e3e0fe81588bdb07f40248d6b1d563a7c3f692150559079e6f4911f1b3905c60cb817103ce48448b3852d03324502296c27b1d39079e0b88277032e07f47d082eb1b1e3974041827b009a079a175c27722ce44cc13d8dc2830307f46f48da7076245f48ae82b282e3109c0c091df02e106060fe815905d505c621381971f4205c483a8180884f07f46f4815987620df40ac82b283033e9c0c09059008a2eac164878485d73aac0cc8f3c830337a46d3817f870e480a0b8cf9b1b39026e0b8801501fa05fc21381811d423c1c14182eb1ca200dc03887810f5a4944769811d0a5a1e0c3c7809b05921f3c79781bb0f62043c7e285ed230e3f1a3d8c78110720c343d88341067600ac06b86eb0cd21bec37f84711f923f147df830509ce18ec35d47cf823a075c186810b03d6059c0f985cb1ea10bae0c08ea1036a0baa3d8c1bb0112018c3c0913d0f5a4944769806903ae1f342709125060a41c47e4452d9e0e065c1758e5103363e4c79742eb85063c1c08091690f61060614183d91e0e0c7c08b803900e21e043c190f10f1e43942968175026a04dc1b382eb1ca2026c04e86a505b21fd44048863076a06043dcc5370b650bae7838283007201c43c190e50a5a05d47af87810f5a494476981d7227a0c340448063011e04048b382eb22021f3479784e10376449418283411ea21b347e4452d850600e403887830fae065c0ce8e51020245a48b380ab1ebe0b240fc914e884f05fc0b88f071ae203f400a831f1f6a0c0c0e1828306fa47c42828ed31ebe0a64213830305060df42828f5f038635c418f8117007201c43c0878321e243e43c7825303ee14b4728819d0f7114b6141803900e21e0c872811722d20bac8b3823f032e0d8c09a44279d42109c728803700e21e043c190f121f21e3c129800f0a5a1ee604d817d20760272296c19b1e5e458c912442786060a0c1be85051ebe0bac8a984268a0b07e48cf90e704a505fe0b880fd002a375c0bf8505061a375c0838f070a5a394414e833b06861ee41ea8a810df61a323dcc19d03363a848c08f2e8f5713fc238452d8a5a1eac6eb452d853a375a0bfc01502e2375c07e817f0a0b09ec16a417f82e23ed400a8dd7020e3c1c07e817f0a0a3d7c14b908c8a0b0df40e18303020e019c044806303f2094c3f190dd210a1e848be84e11da60ffc79781cb23a905fe0b88fb501fa00541be8f0701be038c1878fc902fe0b52213c3ff1e5d0b568ef8f5e82ff070c181808900c607e412987e321ba42143d0917d09da3b4c7df859520d905d608b87e082e303f400a817f02e205d42138e3305060b5222fc10f23410b5601b8d4f1a9a0f6417e81fd00e21e0487c914922c20acc156834d076e0b549214427850605d4213845f0f02467c0388f030072459c0da8e7c88bf06e4186845985fa4732213c101011e0c342138781233e) (q (ReplayFast.packedGroup 6 0xc4c0724e258d16423a700c1150232381a6fcc12b03292d3e0308b4e9bd3016c01946138c261d243914ddf81a2033c3b586e49baf0bd40fd82cb0559374607180d11b8709bc00e90f69b6b0744092816c9b5b16146d3c4fd08e9293e27b8a4e9b3b06f4887815c868b074c1e2831307e10cf61a280cf067935ee15386ab1f7135d61bf8ed09ae718043124d718a6a16742ae4d6d8c7e35ae443887a9ab718043bc4d3b8a6a34ea6a7c7631a9b17c46a2c87511b134ee2ce87630aba214c46a4151823e06320a5c1510036052a69cc5430ad92d4639288b295ff16ac3f84a4f883211c2449c7f50ad9114e311887f11251126224801f08a52336459877f0ded22fe02a84d30826112a433c73d0e9d1ff62b787f58e321d3a3f8c5430add1fae428887d0c461c3c2ad47e58a8615c23f0c74b073919fe45988950cfd1f662a0856e8fa70d3c1ba47d1895617023e7c4410c691f2e28f85fc8f7f15743d8c85711811e9e30586888f2b1f1c460479390de17ba3c7c53710ce214c2ae478586260fda37ec1430ae11ae6307860d00650cc61988b508d631b3c07243b9916a0d2c40483b88cb70d2c1dc41a383c6068a32ac4f30a4a03922dcc5370b71181e031882d22464374892800b04a917b604780ff01c9156600d823e8a5b22343e5447780aa02b222ec3b107c9115e25a84b90826137a214c46323a201d2213c4fd0392163c14b85bd03d217821c1c1cf021a440a175c6110d110b5601e847d08c60b4e8e88072859f0b3c7f184891fad0b3e23e84831fb90ac60e8812503190a5e2de903084470a648ca41e786fe055a0f0c12b06a206320d9c107009e3d620c0c633089905fe08f81c9034e06320bec2cb03f61ac20bac0e30a5505c604480630606070c86f41598c32486207ec6550cb61c8a05fc59502cd02d618683408143107420d8722813720bc230407d87a60522024c08b05fe0ec43f54045a2520aca00ac01501fa026c07380b9009201146eb80f101ea03a47978fc51ca235d4890807d061a1bfc7d5407d84fa07e47508fb506d20df43ec8252808b012404d80b5016e02e407e801500fa3cbc02280eb02e23942022cf2f1e0e35c46b980631d42477c08b81991ebe07e402281750f4a43c487c876f226a05f429f827b03f2094c12a8607069a0df41c18715076901f688b80fd0136012403e8e5101de3f1405f8f07016e02e400a8ea1033a028418681cd05aa045c0fc81750f4a43c487c817b2396094a05fc27b20d102860248f0700fa3944750819d007e026c0778fc50172039c07e801501423b4c0e5907503e6477c88585fb1ebe3eec7e3857306d20f4c2ac40a19f6a045c1c3917d0f5e1ed487290dd026a094c1b181f703f23d7c14b804d05d208fa03ed117002a03f404d804900fa3c1c05c8ea1017e3c247af804506d206cc0fc907517563b4c16480a124a101f613d807d1ebd02fe7da837d1d4202fc0cb91df1ebe07e40ba825321f21e9205fd07522ce2eac7698f5f059245f40fc804506d2028611087db0f6901f60d991668093026c05b80b901ce03f400a804901e203d4074807d1dfe3c5c71980a11aea39f2050c283011e00e4050830d039a22f48e68f130f0201dc23e84831e223c6437f84d50bf6149a050cf0d014202fc75f40a1870e04548b087b302ad01f604d804901d203d407880b70172039c07e801500fa391473280a102b239740e6840e82b307f41d882b30fda443489f917d1c4a48941bb813785064582050c0a11cba0c3409b8e19022e028472e81cd061a07f48e687a51bbe065c3df87e1075e392c1f8837722c21f7c89491eb05590286141878e80fb026c02480f501e2039c07e8015011e01f4028828301420c346ba8f4f2442075c3d388bd1ea60b4c7a540a180fa026c02480f101fa07f405c80a102b23cf2050c1fd22a60b2415687ed221a44fc8b08377244a44e4158407d8136012407e801500fa0a0c186808f01ea03c40fe80b50172039c03180a11d223d3c08b80392442075c3d388bd1ea63d2c31d912711521f7c164877308123d1c02a91b481430c3404780f503fa02e407381cd239a1e043d287d5014200e403b817f03020bac22e4181861a073405c91cd022e1e940c081970fc106060e680e703d505fe08b847702ea0da43c281970272088c16484310156015480840a1839a0c340478eb9220222f49048e9d1d6639b401d87a700ee3aec23e863b1d5e22a402a82ce80fb026c02480f501e203f40fe80b5016e02e4031801500fa3cf47488f4f0762045c01c82b30f7e1fb40cb913d227e1dd48b384071e4209f403b912708ae18dc0578f4a80fb012407e82830136012407a80b50172039c07e807d014202fe0d990728143028408b8039017e482476d40bf83fa018c1d882b30fda44f4886913f0eea01dc8be9127080e115c31b8ee7015f13c423840a19d5605fc736407d83fa05648004049813602e407e801500fa36b40508f0d061a012471980ef01d63c5c77f8137017e445c73e404982e202847868049017239f40f081811dfe03e478b80a11e1a3c247818e7d008a023c18680b901ce1e141648bab015e065c3e68ebf070222fa0f0cf091e06011413d8ed6814307840508e3301d63bfc8c091df1e060b446b641e1817239f40508e3301de3c5c05f827b20523c0a05fcfaf1a71028669d87f10d71) (ReplayFast.packedGroup 6 0xfe236fc6df01c61b826b6c6011cce1abc6b652158e2e1c7414990c524270c2c137518fa31e060a908c0550155483e0279066a417041c8b15207810a020c068801f08dd48163508622a25b18ec89651ed8a6e156a6ffc1f91bfd391672285f28f2317d43c6c5af0bc1093e2df818e822b0eec17140eb837a03dc5a7408786ee0d1201fc03f010e04540de91ed01d61e443c6910d0eea21dc1278156a40710c42cf900ca3f314d48b451ed833e03ac04e41a981b200840d483bd031936de38e85709b6336c46db84791b6536a623c8da8a3d70e1c45c51e9854e40aa8f3c6af0c79479635783e11d5547760f185f2a3b703cc14082f710ee2d3c3c0800300e147460fe9118a24f0bf4893450584fa14128e7c47b1bb9455600884689bff09e48aa4d919bfe13046c851cd9e8a12047a451cb8c061a5431251c990761f7a8dac6010c453b1618191be9c6338240de8e049b5736ac77e819d1c8536ae0cf81991c6136563d681569b2712ac3444d8b83823b126c4cd891b2a361c0cd8d929b1336246c5819d1b5536260cf81991b11468610e86a30c55241e77083811f310e861d08907234146a61b48626a3432394476913111e1464621890a58a6a429485f48e587522392214c013000a10a28bec2831b813e0e3518f829d5b14d485f49078ce6241c47c4d9b8902121c7564d999b3611e46cc4907920e144c48a517b8a6a156a898c73f23210b5620482d487430e8406e80d90e9e219c39c85e6a03705241e9814c9d97096c3d9815e874344c43a6901b0b3601ac0348025002e45ec2d38907122e23e447e872d0bde21b481990b10ebe0f6435783a1122a23c4339866d11ca242c227824d08620dfc765517ba036037406c85e6a263406c2cd80dd01b2243c333866522f6427c2f348d9a16244c446c50a5a14a156a80dd17d2342427c06e80d9019601b4035806900ce09dc33586730a5e469c7d18ee91bf60e0447883990ed607cc80d8f4d060a06f407890eaa34f243c47c845b120145f62cd917d23431ce44769191232f23941d488f0a32b0f2c1f8519180d601a41a7839e91db23b41d588e4a2fb19cc338917b91f22454483890b22d623f28b7c24522db0f44121516b8fd61e4a8b4c73323ce42fa8b1c29d010945763c3882b090211840038072a2ab0bdc88c47718ee209528a7c2c7079a0b028a0c40908f6118289cc1f9225b0c1412a5121a41e212a88fc04f0105208e411883ca23b41fc238511b8ca63b6a887c0d1019e1dac37450f1882612c286fc5d307f543563a2876ca19316f40ca508da18a09b208cc1c10232057a844c54b210310843915075819603242098059006541ce2df9052a0e30bf412d506d80b21132834c1c502bd416622380570c69412e27d8681084212ca434c8b3112a19ea408c81110d216d281dc45709b540c64e8897d026628c2808c06902ce009c072500380d609bc01480e4a00315047fcc74b0e453fc62188fe98c06188a7f1c1cd1c651fae34d85a308621faa2abc70f0aae18a27e4c8a30ded3f1e25584dc856b182c15a868a9f8b1a9404c88439166210c26644538d361aac30184530cf522768b7889c9f7f1aa4302867a9f77006c8f24fb58d46086419182dc9f5701540594fa990fe22927d3c8970e1615727d0cedf1f370e047cb4f938e82432271fc72b1c7d3e2e393834d07c603b27c2cf9d07023b927c1c2190c553e063008725207d3dfe33582749ef739142f84f738b5a1d3a7b4c5a910cd3d8e81987609c7702540499223011e00ac00c8e3a9ebf0f8c6bd4f5990423a1e42b855a9c7f0f643b64e3b889e1372710ce3b1c7e0ec47104e558b4a1f62724ce830336382a710c08f0122388471f494185a20b2c72a49239c920b347b1491b9236085c10e89229237246c10c89409ceb0254047851f09b538ee0498e751c76066c0ce8e869c7739d404780931c1e066471d4f538a6e15727a3c095012239aa769c8e311de04cc47f4ebd854e125c7da8ed3070e3e12402c80510b139ae2a185c09c433d1c1c38e6b1d7a067c7104f51806e01c27a5c6430e453d1e04780911de639cc0cf8e289e7b22cc3bf86ee901f22544074f2f914e22ca794c8b31deb22043114e75811e024c0488e2b1dea067c73a4f21919e1d8278dc8b31e0b1dfc3794ef9812a024c8d940ed8eae03b271fc08f012238b67168f051d16067471f4e2d9c5a3be278cc52f09b53c5e7878f410336397a789c095012245d271ac19f033238d2788c095011e136a786c77f11653c2e29b87be9e131ec42ad4f078d8a1c0273bc87d112e1c243124e2d9cee067c7164f058332066c7094f038622081c1374effa1d2055a777c30b03fe0a341374b2d96722cb42178b1a9ddb1d4434c86b5112e234c75540ed8d320a9c0764ee7841a083c3914ee381160bd43d04edb83fe0a3c1374ed789d2103423491c909413b462fb85e69d9f13ac206863b08d13b1e31d84669d8b04645a74ebf9e72066c7854ebb84fa07e41104eb383a60f140c64eab8e5a1d82750c10b039a039274fc10b039e039274ec4ff08e93a4637f84f10a5539f618482df1cdb080415f4e69805e184c81781489ccf1a6c6b94e658c0618a2731c05b06e1398625f84bd1c290b4e16984609cbb043407f8e1a8fe720643f94e5780ae0532727c65f04e9392e18683f09c8b21d44604e338126))))) (q (q (q (ReplayFast.packedGroup 6 0x27829c1c3a513c54e0628090aaa6ff13ec84084b89cd700c42a94187830e39aa9bec883106e124a60ac3a518294dee05091fca6f31c9497c5377886647b49bad2d50c55132628684c8a6cb4d945045367a6ce283a9b9c0d10bcd4dc62cd85eea5eb22ac2f7454b8a964bd2865c49521953c6e1938f1aa6df0c94378536d8a961c8a2dcc4950b714dae1ff90fe9e5f0c9c797536990c616d29b3c59f14794d962d08a2aa673143c99c48ab90ea22aa2dbc4970b6d4d8e2168f08a6c30c9c378535f910e2282690c6a91a414d7635587609f4f17bc43788511f4d4d6e27c84b2a6b3140c2f75357803a00c422553558a6e16d29a9c513064a23329a8c4f90bcd4d3e19388cc9e33023c04a80c901ae3c629a6c51313894b8e0b38398a18f4b8c86344b589f212d29a5c6050d5219f29a4c9c50b42272a9a3c35d06be00ca9a2c51320594bb697684dca6871374081852ea6830e944f2533f882612ca99ec35d0c1e1c8a99dd2e3204d2e1e5c386970d321a4c5c453398a162e0299bc5410b4e15b299ac4ff08dd4cce16586f0a15f143485753138eaa4c4a998d1a11f5240b291ac03306ba48d2674c21d20f52eb622d91e6970f2e1c67486a517592e1e34e869f170d2e8e998869f0d362e8a998cd2f0d462eb2997c05101554cb60f185f08e1b1f143e488030eb61c341b5532b840a3fa2994c21d04362bb2388c71106d54c9e3a493258c2a1c8a991c051020202aa975c0e325d54c862a1856d0fe2104c836531f884a04c42b853058a86436e02d80570ae13aae35a930521b63aaa98ec3570e7e1c8a98ad30521b64c5298dc4311fe23a1e7438882807f018c01f5319886610c464753178b4610c42ad53158d6a1cb43af53138a6e3c22988c0ff01554c0e9818882a61f181435a92a0a60f1ca4983530d8e920e7a784c7271e114c2e0f189cea613014c0595081883e4202983c21d25f14c1630286b50cf5211621992048997230442284caa607215c2b152a38842186a74bd2a309653a067408e970336387a951c4ef25454c063d88562a5ff10cc8bd52fda00a3ff423c8ff4a5f7078c67852f98ea6180c34a92f7840a1892434c7530c061a5443452f58e861c8a979c4ef0a5d4bc639d8662a59f033c06892cea5df078c52952ed897213bc26f52eb81c20fe2974c1e313011bf622186fca5cf047c0a352e58e6640fa971c8650f254b86017801f02994b7e00f8244a5bb152c01952db8ac6156c1b485568ec31cc41f08760a5b30cc438052d78ac24b5642b8882a5a713ec18a92cea5a31d0433152cf858e00c425c52cd821a14ba844d08909714b2e300869b1e511e3e3c787b8a5931ec42b052c78a263912962c59b10cd4b0e45186eea5831cb4357875ea57f399c37882790c7d4af62cd90baa577340c3578cfc96170eac1d28b0aa5730eac1d28b0c967f0eac59f52b78d561ad466552b58d561ad468f4cff8d561ad467f52b382662612958d06f0e454abe1d58b26a55b00cc1af92ab8a9a1c8a954c11d073d4a9e02d844ea54b218c43652a389f61c024ddc9bb080934063548d00a543116c31e529f8e661de26b8c1331ae14a463499290a53b10c484b525da4ba333a94dc59b0e9d356e3998d5aa18343042ad5299888a4a5e11d8634a52b1abc7554d9d80c23672949c1e31c8919fe392867ea523144c466528f8a261d44466528d840e0c44163528b9d120ff4745526f819e0334163802d0319490e2d1859d141507260e481f08cff1d4c34a86030cfd0ee63ab83b88dcb0c543724bf38ea21d4c5f94fd19e7e100c7e8418180b60602024c1c3009147c614191f0a3df11f493751e78e5a479a8aec0f522b9250614191ee92472504491445d85fe11728f9c2f723e542d608490b48ef703d43bd4ff18d2a3fc275dc03b1d753b1e2768ec69d23043c7484ea1861a3a82768c1cf1da1088e087822283cf07140f342ab85fe0aaa465c4e91195231e18088c6a43f016c921521b83aa486a127c1d5049d399634a8e649f7f1a4c7df4e4f8632393a90ac3e1113d43260ed921e8103041c04048b181d222c284ec1d5219140f63239214822b0c4c08a429783aa0a5a7e0c68321393ef6188903c9bb33f047de847d1bb14a2631d8770a50f140418a80e4a48313f492052858a1e17ba941c7290eae22ca940c357073549fe2d5874ea4fb086493dc6a31ae549e61858272905320a4000800d05a549de0ff8270a4eb0e0493452738d36188a214c42904ad49c60798770a4df102401e8283070201dc3c0882521f2118c0628258a4db1c841cf50d1851a4342935c4fb062a1a14371477188521dc2934c1f904f6094a933c50103b61dac2f2507183fa41c2932c3db03c63a2a931d26324ca1a7434d8cdea4cb498c69786a119d1498e34986970d2a3382930ca6124bf289c2198a36a36f49748db8ccca4bb1abc3558cc8a4b72f1c64c81331559495621984311631469601b91a487eb163c1fa52538d3618ac928cfa90de1432609690c8a49303140618253248b1ecc0ae4a8783f20c0c12941f5809607d2542ca85151210cc543524385320b7c3198201048548f60ea8150a46b1c8c7e78615006548ce2089044a457192c3d5509b840e426a914c30306fa44228d2c0e9234948860828084a43b03c4038521b89f216fc2f252198c2e12a4344505b8216416c0f546e183ae) (ReplayFast.packedGroup 6 0x38a2a62c30304b14f6e38c93daa51313b494454c38a021b8aa60c315058d52fe27884749df710bc9024e418e4e225a717ce2f033a06647204e2f9c5e067c77d4e7b9cf6385a739ce731c193a1673c819b1d1939ee747819b1cf539ce739819b1d0952f60b98ee4a97719e44b154ab807652aaa5cc03b00e54576140915ca96f00b40a354b580561132a59c121028d52c677382bea95f13e487854ad9dce421aa55c28700e152a634f869b16f9529e06680e10a555296094816ca94713bc99f54a1831a526600d9498a93f0d341db549d83aa0632a4dc1d902d55266017844ca92f00c401783611f9d52560fc82549c470df47114edf87023b7aa49c10901095246103831104d9457e08e915f02c9523e185834283a304940e8548d89ee10648fe548b8c0e118c88cc00d00264462a44c1e312ed521e52d81e313095216209935aa907139c2f75481863209caa3fc4e30a2d51f602d8246a8f70d4439154798e3a1704210935aa8ef13e425854758a1a10bc3778fa9240935b66b6837d225d14b6296863ca8e72204941547189be14bc25284dca8df223446b512fa52a44bc733546d912e2222938c05b1ca52ece17b927096072c0c1d583a91765475e07d91d6a357017c8d5546ba18a09c2a34c6530bc508fe11f83cb210d04de1c08136a8cf13942bb9140a207042403381db2205519608285fca8c7024c18880e4a8c313a42068460841f0b0c15f820f0d11093e092824e8dcb1a14372545f8c161a2aa2ec6c50d154b0e289869b2585516e4288830a8b303cc03a489d8d3a2272a2bc4ed03f24412a2ac34b076d514e33b86e29dbf0dfc7c84ec980da01ac0348edf1d9218ec76c54518266158aa27c06b00d21c7c38b839ea89b35ac32052bf8c021a6c46988d511ae21f4445877f257d35b63968d6c88bb070c22e51f3870247ca969c68525a53fa634a8fe898db1d446364c818ea23202734c0311cd116c63aa85b0a20f0184883544b86fa2a1a882c63b220a44b2a24c487007a01ca8aec7e30f0e01c4002825485a7457424090851176004400182d29b1702246c554478eae4c0273bc7251ced511602c909502911b763a086dd0ed9510e02c844aa88304348a846cd864e1012358c6cd0d6150fe1878e9ea87b015402c81b6a8771a2c7de8662a873023c04a84dca86f024404a85c0a86b293c05784d6a867058c9ff8598a8634f9c95551f78122025406991f6a85f1c6438d812ea7b34f647e984031e8150b638f8717073950ae13183f6a8531974391542787ba276aa12c1db07ed508e1378398a84301640a6536d8e964db2309c34f0c25507e36494170e010b6615382d899031d5c3a98c8098db1d543ab8c6ca82310fc2a285709f631b0c3454f6192463eb272cc6a50a163912729c0952821393629a8ca2859b0b347d88e5905a23db2166c2cd05960b5c72942cd9c9a0b347b04b5f87c20f745af541da7ce3fe2a0dc4f30bcd506614391a49ff315247fc541381c6504aa0bc309061e1a2aa0ac309057d07460e88166a307037c8c1541381a20cea2acc02d0ab150462098032a81f038c15f540d86260b1aa05c6790559502620f84b0a80f0e7c1cd81d702cd4ece06693b2a80b1a9c3455403862e09ba9a8d3510b81500618d86e8a7ff13f423853fd869e3fe28a1d14307313f866f08fdb08fa3f829fdc551030a4fe69ad85c0a7ef1d249f38722a7eb4fac39153f387ba2fda586cb0d07b62c5a582c3e116093ede7e98f7505963eda9f8c39f02521c8a9f7c0cf019a0fda980c72726014aae3a592aaa7db1a3c36482bea7d70d4c1aa8032a7cf0d649f353c780d6036c9e3458d8b1a160c39153e9819e034437453e786b600ca9f2c4f30a514f8e18c826ea3b7018c8ed53e18a1617ca9efc74b0a9a0d6c39153dd8a7a42fa9edc72107350ee639483b897f70f741f08bfaa7b30ff41ff8f36a6cb0f6c5025243a4864d929ebc3610e4520a60328828a7ab4e4c4c453d38e7e4f3a090c12102461c8a9e8c0d101c207ca9e7c35b07354ae60e785e69f4f1c9c7d34b03a5722c0a9e6c1f3036d2cc61d58b30a79707f402453c987ba4a529e3c06901b20fdc1cc44a38d5614c222bc4db08ae128c83b4c1593be0e944e44bd1982a2f429e2c43126553b9629b93b89dc3167c4e54da39dca368c2408ee0835f06bc2cc53c3819e03341fc53c1882211ca684c5370a6a34225a0c53516814efe29e8778a5431aa495053bd874a30725edcbdb074a307a9ddc43124a54ee69b488b4a76f1cbc9d0875ea76b4e3416e53b381a217a29d8c3e1119e4a529d7d0e31ccd4eae21993aaa75b0fa4367876ca75710c464353a98d524be228dc5210a3603929d3c43b0ae14e962a0857100b611349d1c03104854e868ad857aa73f1c4c2da539d844e08d4019538f8d564be63518725112e22d497c88a3111e1bc4165938e8ff703ec37682fb0ff53ed604b8fb4991310cc64451bda37a21ea7b1cf63114132262188c88a56b4e042f04d2790fe399a690d2b51a42349a9cdc5a322d54e6641b88828fb3169c3ec4d4d9a9a42c29cbc50f1c894e5685991ec97472e8c34986990d2a2e929c9c3a50756262a9c8c3a513dd4e3e301867c8efb1ad43be532b8ea64caa9c6c7f911094e2e10c8988a71310c48f6538788624c4a8b5c51322d54b0e3f592c29ee71ce47b95385874a)) (q (ReplayFast.packedGroup 6 0x13470582791c1a0a54042427984f23d2c31d882d21ba44e26dac1050aea36d4702952d241e102470a4db5aa4e482c2798e111b6a386aa96c1050396059c00d904921ee386c31c829d1c21549e2ba85771c3a1fa42fb906b0fca16b2a8fc0f500e9474617c8e12a2df07fc8b74db58fd23854204863924411fce24084791b0e1fa470a4639aa4e18e46c344cb859609e41964043890222dc8d784cb008638622dec301055a1fcc35d438d811647420dcc05b037206fc0de81bb1c26381470384f30bea161c0348091024a179c2f08db50ed216f41c682032a3d54ae13c82811c16361ca51d1f32052386a8f9d1bf1b0e444c0829518a37f03ec1828281235b12049444d3f899e528a454c279059622a2424c4e909ca386470d80952205211e2678e14907316fc84747fba3e63812370c31b0a330ff4709424fa37e3812022c4bb0372011470981c3038a381c70285bf049e04941e78194808b13e405b80c103721dac926940107ee1bac33b8685075e145c70780451091010e2728519113220e4891884708c6475c2038013081212ec0218e148a330bec37680fb09ca1aec35f86770eba1fec2319123109614642f5921b1c0e070c0e08e131c0a0c5c1c886e08ff706e420390770b7e381c0e181c11c26381418b839107f1010e27c809505f61bb427294af26b616fc33b8e070302070c0dd81c11c16384c7048e050ff6383431d82790d76010c12a47fb80d206e437680fb062e0e4407281051b0e0a2c31c817d2922383a265c40d1c32102470a8011001a101c17d86ed01f6139403287a3018e1e848d6884d103243f48c684bb0a3217ac26586bb0d7a18dc31d875d1c1a52bc90d85af1c0e06040c18e0b075e375c7078fbd1e060b2413b87fa8d2f0a1c70544cb881a102469e8d3f0d2e132aa94ce110c730bec07d827709024a2470686ed09ca34f41478e0b007601d43c087890f1620e43ff884d065a475c16486a505960ff4707909b0cee1aec35e863921fd549e13b829505363834705945708f238543f49518aa4b075c0b581650b0e006c70e847f0906386ca91d0491b0d54862018e10aa3f3f3c019551da3be546e13d8e0aaa33100c70455178cd611c27a5c63b081213b42344e0387760f5484346498c923d2a6fbc0e50d6213cc3804c7d98fa37dc240901298fb11e423e8e0298d31d4c6344c3787ba317a5ffcc7d07b630ea5fecc3707b631e25b2c3e107ba2ff22c4c3e107ba2ffa2c0c5890b021c8a5afcb5f16ca0f6c5b855158b1e164c8625365a6ca509ea1389eea5674acc51c5513935e25a409989a498d31d543ab8c68a8ff39847584eb9a8fe3ae42608e1aa8ff130c25e8e18a24303d4890947eaa2306f42bb815caa1f12f4a3f8679109220ec24e547f897a51faa86c39d03a604baa85d40909620d84391550993ca078c4b652b3a5662762a83c61125e154164cc81e312cd540e73880e4aa0304ac0c653f387c24fca60fcc1f07b63182a7fcc6507b630a2a7ec3d116c147de3508b72a037113c20984da9c570074018844e8343078c0d041f181a603240f847958f2a38aa728c50f0be538ae04c81330349252e1538095011e024c04880991ca238ac24b817312953bde22094389de3059c1ce4e839e8e009c00c901a9ce3035c8fb48698e4a21a2284c5090d1938f671e819d1ded39267248e709c6f38dc778819d1d0539ee06b80d31e8e16ac2d385e09c73067471c4dab9b5639eaa7dc0d501a60fc25aec0c916b946e606491b8a9f30254049868ea9ef15ac2274361806200bc1b04db7888236dc3e753258e824c92a7ac02f0a9e53cea4e85c0a447024c04a9222a52f111c94b54f18c1e08ac3e754ef8b3641928bfd17f11614ca6733863f0426092c14f4be59382277c099896c968f16fc835425783f209f412b4afb95f62f9410c8b58842f4ca45ce8217168d53b63098a54a1c7134408184ef0a552aae871862289ab325c0998aaa88ef135423b54eb84ea0a7aa74c6011e514cae34a932aa9cf1cc43a883e31e415396308868aa9c71844368868a8c2719ac4cc861329c30eac4e7508d8cc642349c6c38b0e45184e33589990cce29643328a530c261b449c646138c2619ac4cc866714b2199452982eb271b295c1e583d113f626d410c82a723964e3481046138c26279433594df87522662a5ec58520f1423618b908c8c271d041a786130da21934321937f07364fc41cf87230a9224261f781668c270d3c27c866b0cca1d0485583e707de27ec484841f0c261c8c99384b90c8e174c1cf816707a2006c08e82430fa5107e20f85bb097124263ab86110e820d3c39186d105d624243328a530e4a1db41f793a10b7629242f083d3200225eca5e8a2ea9bb0e6c1cf81d727e240040b354db8a8615bca6cd23d0b81535e86294d6a47f007491f54d7862e0e2c13650ad80a202ca484c66514a624241d086a30d421a5434d89b5143e295c52c86110da21b0ca2e8f93094a076c7198331215953562438fdca9a711042b65431a86200caa1fc501287d4e8628084f905d548167f290aa90471cbc9d090b08873102c24e8823087146f629b86030866481424b91bc9cab39542d294d180b215b2853d17b0a6a429aa67c3e3069a0ed2a66c7270e522722a65c33904de3ec63088fb0a9931abc3968530a98f147c26b46c38d860baa714c19f0332) (q (ReplayFast.packedGroup 6 0x46bc3bd882702aa1dcaaa4c64d040e383c0ff8e0b0aea00c401480232a8a385c2bb8e1d0a023f7c3b581db23863b44a888110aa8f081c70781ff1c1600a401183011c3e550c7ef554589fe47f2aa1c3011c3e0bd4708864d23855506704926b872254c28f9c2891c15003613b8503052a0a4c147864d1b0e3844705803b23e6385c24084e52a3e1e048a488250f5a207c0068dc32a31003670883190dc619dc6eb8e0f0fba49ac1bb8e19081a518425085af001a3814a4ac3910a3100362ba8e1100d6003487d8e1d1c0e0754a3185e10bee04428f9c03b0c9a140c27f85e323e6385433b84872a3e1e048a4881f1bae383c9358e191d72138c205849ca3e70c6427f86e2a3ab01fca8c51418522548231cc07f228238220e6c37f1c0900362bb800c80ff18e470b807f0399374618791848c73041431c8e0d052a374400f90f68c7347540e6ce13039a488203fc6391c3e47cc706850100fd47ce08291f3052a43da8f9c295003a0c5c13786530c9a385c31c8e1ea3ab13f403f4fe3949e38620e6c29d07fa384203fc10500ce073403f8e170c72387c18d91d480ff019c0828fe31c1e444c7059221053a384417e81f904ee092c0e6807f04a61f7c8948dd723e6387c33c8e190cd6293a8f9c31b245613fc01580e480ff0ddc0828e0d070201fc702508b88023822712c3b1030511b670f86ed09ce03ec31b82f301c615d42368e0500c207147658e0d062219647078ee310d61aec33c8e19292a3892765c1c500c20e1c7659125227644fc007825a9d9700240058eca89971bb407d82f3062e0c4c7068e0f23e654ac70591272116132a236c46d24955256150953d0aea16542e18e050c6e16fc703953f1c220bcc0679541292a386aa9fc2f306160c347068e1303fa0e1ca9f554181f6362aa9fc25b0f660462a9ece1f019e139c27684eb1c36385c70c94e5211e170ca4ac66720c122a670281c11c0e18dc2ba81fd2a7a384c1868e110636387c3a380e301b603542cc846d292a20e470c86791152382c10180330256420aa9ec2f3038a0e1c922825aaa77419c6c3549585421b54a7242658c6e3874179804f00b6361c70580f5091652e43c090f904ca383c1888e0d04fa5252132ce0b0c6e0a8499a8e0d0616099470882f105960a1c5735539837a06fca9bce050722384a99ac1fb05fa09f412a52cf821e386c27184e509ce386470b8e1f0832165499a50e7a1ce01d28e1c1071b0e00ec0858e09021e386c07380cf037a4b3c70691c309c61394a658e191c2e09bc13a948d04ee0ddc2ba807121d205728e1c0e7020e361c0858e09259e38340de803b0116034406791c31c2e54dc137827504ee0ddc03890230f020bfc3d68e1302ba0e2c1c9857526f5470e0858e09020e361c0de808b00be043c70d80e701a2033424082d3297215d43c0878b227a21dc42695270602384c70f924d0ed61bac8e185e6aa6f00c40688470a997138c2728e191c2e5454a4652cf837a0bf44a051c182ca38128bbc2f5059647048bb510f862e00b4095910f0e464aac3a38274a21f044c017802d012215d418b806b0cae09d41bb92cf02b61edc41787ab1c2e3f7c926910f29961a047088e190806518470487f31cb94b3e0e9838b062e081c1e282c70d063fe49558194a1531eb485483770722057470250a98c9a1f723ccc3c5213a01b40ed84fd1c66039c3cc8e11020e361c854926f92823832854cfbd066652447818749071619643914799878a427427e81db1c661e6470c90790b7e4b3c2c981950d0e42a23ccd537078a427427e81db1c66039c1898061011a138c3d1883f0f32387492085851c2a3984237840b093a00c433b82c68f3301841e280930f32065c759926f068a006c017861127ed54de0308a4f27fe36b470c802f1c3a3acc0cb8798a4eb15d41829537205249d470555378fc642141c0815caa37003c12a519b84ee04248cd951a809b0134a8d4dd18ca637442384429890210a431b86fb0dcd54d6033810701c954ce1bb839121f63812a98c3ff1c2554be24084831c3654b62fa8e1caa4f022c17f9124aa2313d43b585f50bcd49261ff8e089bd33f3c6f4515580d652ac0388e0b006a07fc01e80331f9e38528a0d20b2a41440e0ec81669b8738446e18e0d237e413a6e1c7f31c2203ec143803b00ea1e243ff8781104a370c31b9049209f140470f50499c220a1c07d82fb2a521bb4781832d0596383a6e1d1af1c3213ec0218e1e9b3b5484704400d850a41247068d9d001a0bcc05c80c1018a0bd417c82fb02ba383c7098e1f210a081c3c394ab1b0e413c70d847f28c2119c70c86370d0a13ec13a940107ce4a326cec82b105e42143c5951102b605747048003016e01c46e18d86801b4124706800d1b0e03cc24194ab0f021eb40ad815d0022030c230400da206139423f80fb08c200346ce8dc31c11440e70d904f09da387c18c88490a31413e8a08e15052a413a824c2f7070245540fc92691c3e49243f187e721f242144178781023254440ad815d1c0e38240088003016e0714048846100e2384c3f98d870636440c70d4dc38c72387c08283190c9a0a546e14639a09218e4708515585f613b4a95863b070209643f187e7210a20bc8aa815aa0930a749104db5839a416a31cc105241e38542048db5209243dc31c8e1a9b6b04149078e151b6a) (ReplayFast.packedGroup 6 0x18ec1be922924d254ac1418e0b1c221f8e8ef8d868d6f049c09284ed09d6385c70c909329190bfe70f82911c1a018c092802f0c6e1adc3a387410e920bfc3f184e709da386c8228e168fc719dc31b8e1f1c0e070c04480b90f42031c43590fd0d824e840e181132a6217a42d783dd03050bfe0928e070522383409380b9005a453c707837d05fd1ade70f81251c0e070c1488e0d00c6022409481270172044c017802d0e4618448a78e0f03fa0ec435b82b30cf238643f180c721fa060c2d790768fc7049c092802f09ce13b470d8e172126411235bc0890172044c3f7912921fa1e6c0c184ed09d616bc70b908f1c310bfe0e183d900c6022415083b120e20f2460087e3227e205c89286b708b90a46a9882ff0722384c148826707fa0ffc708905b1c110a4601080272a620a441cbc0e701ea51640724291805a09bc13b83971c2e049470382ff0722384c0e180890172492470d84e507fa0ffc7088e091dde0a443f98e0b1b0e00ec8d5524985fe0e4470983971c2e00b4137954f1c3e0084013953128824922aa7c021004e54c49558e1b28b20394a5cce5d021e3672a2cc4f31c354aae14a8d870cb30a4ca94439785fe049c09483970e46058c017865908e5198632c86610e45450603f829d1b390bfe0948127005a0bfc13a4d59851e382a17fd53102d61d1c323872281730bcc17f8e1f005a553c05c864d04e902e617f8e1f2a9e19341ad837705fe387c6ac954f01720bcc016826f04ee0a4c70882f505f2383c709868307220e4c3918e05025a381c8a08d7700763b6c70542ff9ab2553c179802d0d4e0bec70882ff05d61856149826e85ff0bec708954f05e600b417f829304d90bfe6ac83011c1e1a1c17d8e11060e384c17f8e172a9e031406080b905e6044c016837706b60e441c987231c0a15440968e070c2a18dcaad82d502ae38548429047243e1e1c70d8e0b090252e230ac26f1dde09dc1488e0b1b0e00ec6bb42ff9ab2553c17f8e1923a2185470f51d1805e00b4727865f0d020d6c955461585e6553c01686150ca609d230ac2ff1c3213dc6ac83011c1e1a1c017835b0c290bfe6ac954f092a47441ad82ff1c260e44a2c8e1f05f6384481e8688a8b33814017865f2a8a1534887812e85ff0d6c6ac954f005e0c1c17f8e1f1c1e197c34192aba5565512a14c3c51c0d474624a8d592a9e0bcc01682751c9e0baa6acd54f1ab2387c1808e0f251a0c1ca2c4d598a02553c1798021004e00b4a9880e51ab20b1c70782f51c22193419cc6e3067209ba6acc02705e60084a9880e52a9e00bc00d802d268e356432b82750dc609bc374833907ce474470846578cae50a26acc02f004e008400d93472a9e54c42a8812d0a9a356484dc3cd21360f22aa7ce0d06060bf47098e0f07763834a9883031c260bf470783051c3e1dac3c254598776384aa05c7670d061c8a93ad515006211ca8eac6791c1d46e627384ed09d6386c70b8e19012a22f2008c1c5227a018407a95271c1e1e044128009002221dc18182f91c1a38448dc8d8723aa0a4c781524587fe042c70451d58c6e197c45b8e16a3730a443268f02a21b03d4a248e151f9e01cc240848b1c2e387481e86530b0211ca3dbc1c500c203d40008007000600ec0ab8e0b0f6e4434777882f0c6e22dc70b865f1c3e466e2738307224905c603181fd01ea0a0c1be817122c2381c89f9527038a3814092918722c748ec70e42238612088a8a8c28128b1437e0879162a0530c3c8a84d8b81e201ca19fc7e721f220bc3c08463000e01da156c301281506ce07a95310c6e18e46c384810366383418582931dde3c0c801826f067e382c707850109f207dc164803b1c3e38641808679055a1fb489e828900e906ce31c8d870c6e139407a80652a6218ec70f8501061e1b8c92686771c2606cc8e380e51c1e02440fe80491c0d06ce18180691c0a07144a0408189e604240408e1d0bea14bc37f954e81030424279804d1c2e019ca9890291c164754708829d036646e470a80e5238a102423d830f1c1a387c8cd9456809b013400f80812a9d01369ff804d0f33194c706404d89fa11bc2ca8e050b1e15d49ff863700fe3824033953124ea386cab080f50c8a192c8418e1f060a362c76587991c0e384c13b804d01220f0c09590f727ee065406790de8f334ffc31b84fd08de15d42ca8e05037a491470980f5071a362c70787991c0d558693a8e1b09ce5582922c387248a531293ac4fd08de165493a9561a456387aaafd0dd20e149d603f8e091c0a06f493a55518916121c70e92411c2903d607a80f92aa155761418770aab718e46c35559a3aa361aaabce1f1c321064915422385be088aaaacee7058d554e07080cd0a5d03de07b80f32aa3382403f8d86a28345046c3554f80fe3672aa6c4751c2d450603f91411c11552e329826eaa9300ec705554789da387aa98c1db2a6109861308e0883cf1e043d681e6aa6354c40e78e08a64b1004709477b85be0cfa30ad2ab08dd09862008e1082ab48b470a4023840e383c04581ff1c1609847029547062e076c0fb863700de552470f84ed0046185470c81551c3639740878e091c220a1c811461581a209a41038209062e076c30a841f264a0fe220fc68b083d008e7058e0503ee00a4011801d01ca13cc27c8e1b1c3205543b9d0f71b0d055620680650076)))) (q (q (ReplayFast.packedGroup 6 0x10048ff8e08809b073402687988ecf0c341898e111c1e03dc140838c809b0124702838100991ba61418e0c8c9f384c7198e0e8c9301247028021004e54c432441cd805e073423846499fca043c70991c5070e38322d8c6eb0dda493470f4339807a03d489085171c3212ec8394291878a383a0e6c04d06ee0124702802d01c609d4093c3811c19013627e801b009a386ca9181271c2203dc01784710c6e11bc05c8291210a45743cc4127809a386c017847108de00840139531039a043c45e9029238e54f2026c02f08e218dc23780b901ea161470e804d1b0e0ce4148848b1c221ed4842812721ba1e1c7068073000a096a19cc02f08de161470e80b905221ed484290dd09161e1c2cb83391c19165e07b94490a3351a470a4127804e00b4a9881cd0616471445e91b9024e386a19cc28122a20014129429180923814089857502b507360248e05022600bc0e6830b061a0c247068e131c1e11bc23885750c6e41a43d99070839b012470280b9022600bc01080272a620394073810b1c1206f488380891c0e04ac0969082824f138c70f8e190cbe474419c41258092073208cc64b1c3d03f613a91fd06ee15d408c40638f8246343de913f03fa0e1c155832304a5012601780fd1c3e049c02487ef1c2d012602480fd1c3e0c3c70883191c1a09fc18d8e13062a383c462804901fa387c18c8e0d00c60494703831b1c260c5470783b103fa0c3c70880f70522038c04480b9022600bc3ef913f225243d489282b3030613a433b8518824f03f470f8129024e192207ec04901fa384418683090616384c7078e0d0b2e1f7c2d8863706fa41c22d8c5970fbe012407e8e11061638341868e130612383c2d88e1706fa231a2d8c04901c648022cbc1251c0e012407e8e11061a384c1848e0f07620c2c70681fd0522038c05c8113005e44a487a82b3030619dc33c85198b5e12e470c40fd809203f470683170a3103f602480cf003603f41cac27705021dca130c0f70c7637fca518e0a81fb00bc13084e709da386c07e8e1684c3018c07b82910092049470380890252049c05c802f0f4243741308e130522049470380890092038c017924b1c2e18ec914426181c60c4c70781fd225a098470b42918092038c06781251c0e04a409380b9005e00840139531016e06ec0e18e091c263f7c03f8ea1062e387c6c38e111c1a0a041308e17251246fc2418e1b226e3872130c5950c9e47f2024c02f04c201249258e1681fb1654822404981fa387c1ca8027004254c413080e501ce012470982911c1a049470380b90c7613b42cb8e0903761ba22cbc0e700fe39741c2c7f32512361a07ec395004e0084a98826101ca039c0248e130522383403181251c0e02240948127017200bc2d888170cee300470c80fd070a1e7c391868307f2383c1bb816303fa45843ef913f225220ec89282b302ee165a1c2d53100920e1470940fdaa62049c09480491c26205c6008e190c6e03f43b38e1698031a041c28722902f16c413080491c2604a4093864928011d9e1ca8027004254c413080e501ce012470982911c1a049470380b909d21ba40dd8e0900fe39743f987711b0d1ba6044910929160ddca9245b180921dac70945978cee18442509545081a385a1cac2610252049c01783952106385a1cac0272a6209841488e0d072a387ca958e112a6a0e221cac127025209841488e0d0c920124709876b0dce1bec13f8e10870b1d9c1ca83f884c30a44706826109fa385c1c2904e87130a0c6c3426184c20bfe27e8e1684c313cc70d82911c1a0e241308e0f209e07f400d912d0c761f9c41782ff081a117627c8e18871303d4a2c4385aa563844141951d1b0d098627082911c1a049470380b904c206ec704850109fa13cc03f8e1f1c2e386c6c3863b0fe65572130c4e101a2012470982911c1a018c0928e07011202e400d87a1224a437443591230a02387c13084f709de385c70d863b05fe004c89682772a5638441c2867723321aea1c2c02d07760b1a17fc0d1116e54ea130c1251c0e022405c84e10522383403185011c3e449489180d10036386427e84f31c2e386c31d91af2a75012617f850105fe04a40938649004e0084a9880e504c243f417f86b7024a381c0e182911c1a04a40938113005e00b43cf80491c32416c8a790771c1e16bc7124049805e0bfc3f78e170d6e049470380890172070c1488e0d00c6049c0948027004254c4072879f0f4620fc3d0918d04c2205c87e8113005a34f42068597229e1ba4707875d0eca07f41d8845d05561c8c024818307120e142ff86990b61165e03195310cee12842d785970e461a0c60045978eca165c2f4505b80c619dc3428c01a796383a3cfd5310fde385c2728e1b0f3e13a470c479f8f3e148c292935b20961b1439185970bcd1fbe2ca954484c30bfc35b81251c0e070c1488e0d00c6022409481270172031c13084e509c6385c70c859501fa5232130c2ff024a381c0e1808901720a4470680630d6e031c01380212a6213840728e1b1cba4764130479f8dc61b9c34087650e451ade01080272a62039c07a80e509ea386a17fc021004e54c41cb8e1f024a381c0e182911c1a018c04480b905fe1adc3d0912521ba448c3f785750b2a385c31d846900261e7a3f7c2911c1a018c0928e07011202e40e186b70f42437401784731c2e) (q (ReplayFast.packedGroup 6 0x60a0e4c15b1c1a013470b80491c0a54c42ba85771c3a072407a80f7072e386c70880e30bea192418783090bc2387c707863b20e247240c141c9809a385c0248e050aee38742ba815b1c1a018c70380b90042009c0e681bd038a3824709807f0762361c70f81c90706386c3f98283251107262fb80cf01c641ac0c281c8839b0124702815b1c1a0e040248e050aea02e408981cd0492387c0929106849307340ad8e0d00c6381c0268e170092381403080b9004218ec12491252212448c89f952b04b6384400981f923c6118c7058e1b09021f8a124c04d1c2e056c706863b0d4e018c703802f0042009ca98808b011a24447078e1909f216fc25c80e527661a1c96841cd82b638340318e07009a385c017953101c60734045808d1c1e386418a85bf0972387c2f486870c764b4448841cd839a3844067815b1c1a012470280610172006c892913f0492387c18a8e0f072a4582124c04d1c2e02e431d952b04b107360ad8e0d009a385c0248e0500c202e418783091c3e383c31d808b049241c20c0c0831b0d056e0ad830b1c220c5c70981812115060e0318e07009a385c2d785bf119638620c0c15b0622383c04580b90616384407b80491c0a018418b8e13038a1e8c41f83191c3e038c0318e07009a385c0c085750aee38742fb826120d638642d788ca8303056c1858e1101ee012470283171c2607141888e0f011602e40898b4e82b7018c703812d0256012470280b902260084013802d2a620e5c0c1815b1c3e195c092850104ea03941bb913b038a384c3b5910f0bd64eca0adc18303020e5c0268e1700923814089802d039a361c240849b0c6e119c415882f210a1e2c303826d06ee056a303c04d1c2e120428ac27700f1126e0e68d87009a385c016849a8307060c6c381cd80c6381c096802f00360084013802d052a09b4137864727ed060e0268e17009238142bb8e1d0aea06041cb80631c0e02e4089802d2a6207340c181bd038a382470985f7076214542ef85eb83160fda28ace1f0302018c703812d0256013470b802d0ed21c8c323849b8cb209ba1d8c5010ed63b42130c4f9168d07360268e170902018c703802f2a6202340008e1900e613e42df84b10f16178425d884d0bd614520c1c061220e1e8c3ce8377105e001c13a8637116d06061cb80631c0e013470b80491c0a018405c8113005e0084013802d2a62386c1c184f31c1203940de81091b0e060c2ba85771c3a17d42f085af0b7e3864046840d0f361e7441d803d0076126c70a8e0b097606020c1c0631c0e013470b80491c0a02e40898b4f1052023423e8e191c2a16fc823412580c6381c017802d0116023470781251c3105ee31d952b018d049627d8685058e062c25c40c78c0e4464234406380c6049470f80c71c1a012470281c10172009ca98830f0d6e05eca9a89411b0d05ee092904e80c7012470280c71c1a0e047088063018e38340268e170092381401080272a6205ec709818309c2139442480e51cba361c45c8e08830738440bd8e1301ee049470f80491c0a0704044804d1c2e02e40898021004e54c489d85750aee38742808fdf0ed654447688639022105ee03180f7024a387c0638e0d009238140e08089009a385c03080b9005a54c40c1879b119207340bd883b0aea15dc70783af1c3a140416386770d0a386420684a10b5e17842fb908a8307013470b80491c0a0084013953109c213940728e1b021239746c391eb1c11018e07b81251c3e031c706804902de50bc70281c1009a385c05c8113005e54c4071831b062a384c70783870762018c0e6818309d213942d78e191c3612e436c85e9229a15348a24125818e38340248e05038202240268e17017218ec27686150d82384407b8261024a361c1c387671c251b0630a80e3009a385c0638e0d0c76012470281c1022654c4184830d1c1e384ca9f83b1070e15d42bb88c7024a38743ef80f521ea386c3c881828c2b0e5c0248e05018e38341c08125809a385c2768772818f00b409280c701ee38441858614818f1b040248e05018e0c4418b830b1c1e384c708837f0399031e0638e1f0112012470281c1017205bc09286c1009a385c089802d2a6209d4137837706b64aac89d812f1c3615d42bb85511c3a1e6627985f50bc1031e04480491c0a070405c8061024a1b040639085022600b418c827506ee055a360c04d1c2e0084013953109da139470f8e1b063251048ec8d9c824b05bc0268e1700920084013802d2a62049418b83970d8209b41bb835b025e15442a6877309c213b40728e1f0ed64eca3b9c0491c0a070404480b90226441a360c6c11c22049418b8397009238140e08089009a385c03080b90c9a387c8a084ed051e361c43b8e0b0f0252aa360c02d0d820a4c86c46c18112012470281c10172049418b839700c2013470b86c11c36139406390852a651b0609283170526117a1cbc021004e54c41cb4125809205bca17802d024a03dc3604125809205bca17802d024a1b06708829321b20d6c1ce41258092381431b8e130c9a387c0928061009a385c27681c1017202243d0886b039a383c0bd83af251a19dc1ee86c082f7013470b80491c0a02240e08113017244ec2bb8e1d00c21e6c87a840102f638240cb91fe839b013470b80491c0a02240e08113017244ec2bb8e1d00c21e6c87a8ea5032e) (ReplayFast.packedGroup 6 0x18437d81b31c350b5631b82d51c363a448288a4f09b90b5627e82d48677140c2438eb92242102ca8f86a90f02207c24e42d58c72361c19d82991c1600ec05b8e0d04ee18dca9885e31c2a121ca8f878121f2512c709830d05a90cee05b8e0d0c6e374470f863b1c2e293c19d8e1b1d22414426e433b867e0c24170833a867f03d46e88e1f016e383431d8e170c6e293c70c86391b0e383c19f8e1508224ffa19fc6790a0613ac01e84871d72102c21c950f0c3a4832188c7db0f110b5603680e5005611c205bc293061602dc31b82931e06383ca9883111c3e0c2c80182d51c2e18e46c3903d090213e43478e190cf218e46c38eef1c160a4c1448b2686230a4c185918485ab0c2c05d42cb84ae00ec8734261a18a09ba127c5951c090926165832c820f041c042415d804254c40b3412589ca11e48fa40fd9c2e38342808e1f237e556205dc29324ea552a03ad53109fa01d418581c9017501d66d68e1d091613f402f8e1100ea47f42ba85952a2a38142cb87810f1644f43d6884d024a09dc124827501fa0ddc703815d0186071470985b106721462124c0f5062e0c4418c8e131c1e387c0e2808b23350496138826f06ee0c5c0ae81c51c2501d66d68e1d091603d401884070822106470a8e1909c601d413b8f0327c6383c70f86ed2a1d01d62088e15007a106470c8dad1c3a122c27e80f500ea44843768e1f063204920e6c2891c16193477741c983920a4c93c41c99dde382c01d810b1c12043c70d805f01ce033ca9c828900e20a4c89e826f1e06532c7079527238654da0c1c03b01ce362c03a8e09050e042c7084181804254c42ba85771c0a0e440b6415f850203dc89e807882b7385401e848b050216c48908fe2825b38140e2824e824b1e2c4268781103e138c2f18e151cc200f4890840b23ae127437594531c3d03ae3058634818f00ec17d80f7251201d4706878100d64524a9882fb1bae4a2470794631c1901fe18c864d20050186030850300fe39746ce407f9c221be427a9531018e1b8407580e50126383c03f8e0d0c9a0492075ce1d00ce01b46c38e17090623e203fc27f1c3a1b8407b86f909ea04b487c87810806382403f80ea825b449c31b8125a0ca1b9a075cd8700f212242418e151c2e104491540c78df213d42978e110bf6546205cc7fb1b0d018637c84f5021e02e431b90df0c9a192c6c38e0d1c2e14ac297952d0506120c0308e15099e3864274840d08c60cfc41791270f16383c03b82232a91018601e84092a620a0c8f780771c0a1e04034882500c2013423140b989ea043c37c80b90bea14ba05dc293200502e627a86f920ca4152040c30b0102385c13786372a62193470f91b905aa03d405bc45f1c350206185954a80c7380c7594049832a381a022cd870176030c0628049009a54c40228061861e4762026c0210052006401580951c3213a470b864b22390126035926e808b382470893251c12361c0268e0d09c254c4022876b00c2179c024921b1c3213a470b865f2a2a09bc3399230809354c4270876b0bce15d402280bb004238047038049075e22ec1fd908507160e4c3c3828b22a90186a9886550c9a4932026c0bb018603144a040498ed6030c27085e724ce15d42d7918f1175011618c831b1c1a47ac7094021aa62009c010802f009238140268e1700c6381c095812d008a138427684e909ca387c70c8e1b0b7e12e425886810e461d94826921b1c12146c18c830f063638347088e13010247ac6c3404580c6381c0248e050172044c01080272a62072405b80c71c3e049428080e5008a386c72e91e31c1203ac7084045816e031c70f8125072e07240248e050172044c0228e09037a2d3a022c15f016e0e5c0268e1700fe1fcc6c38045105e1e2c03c4045809a385c0ad8e0d0fe6009c01080c71c3e50fc708815f00fe361c5d986370092381405c8061039202dc1cb8125246e14040318e07005e51842308e19002616fc02284b082bf031c70f815b1c1a0084013827702be382403f943f1b0e0a04708415f816e0e5c0e4804d1c2e0124702801b05a60602063c0b7072e07240318e07009a385c0248e05003600840af8e1123c6386c0638277030638241698d87020e43da0c1c0c704ee02dc01080631c0e057c70891e31c3607240ad8e0d0172013470b863b004e01fc74f810b0fe6361c27c941306863b1c13e8e190dd620b4705886b05be475435d40c7816e00840318e0702be38448f18e1b009a385c0ad8e0d0c760e5c0e480491c0a02e406381bd1c1201fc1c2415f809a385c0ad8e0d0c7602dc1cb81c90092381405c8021004e54ac06381bd1c1201fc1c18d87237e386a05bc1c902b638340268e170092381405c8183016e073470f863b1d96384c18683131c22383ca9584cb224e386c3f3882f1d9e3d2c70c90471c2902de07181c902b638340268e170092381408980b701ea03dc70d8e110c920c3c184815f1c3e383c3da863b2abd07360e4815b1c1a012470280b902260c6c18a8e131c1e07141c391d2830707240ad8e0d00c6381c0248e050172044c2df8e19011a060c0e68e1f0636384c0e291ba839b060c0318e070b7e38642d781c902b638340268e170092381405c863b1d963b5c70986790626383a0c1c0e3039201247028113016e03d407b8e1b1c221924187830902be387c70787af1076))) (q (ReplayFast.packedGroup 6 0x3b2c1274043800e385c278806d0c72361c03f800d1c1a0a04a988e331c1e293c31b8043224e385487c803d0f02454424494bd1c3901360038e170136386c02680b71c3e13ac7f1409b80fe003470682f701ee18e46c38281013604b470980071c2e01b427384e31c3e386404a8fde816f54c40038e1700da013470f84eb1c324444270807f001a383417b80f70c72361c140809b025a384c719953d20f1013603f800d1c1a0bdc07b86391b0e0a0404d812d1c26001c70b806d009a3f7a04dc0071c2e0084a9880be800f0084a988007018602da003c0212a62001c1bb91c1000e00340934007801a383404d8e1b018e18e46c3807f05020bdc12c90f90f021f9c40c882f017603dc0308e1f0ee211f470a84831c3a14140388e0b000e06e42348e090aea13cc8318ed10dd61d7435f40bb804254c405bc0b71e6a02ea063c63b017102ee06384e901763862063c09b1c3601fc0068e0d05ee03dc0bd80b88177026c70d84f30c72361c05d847d2a5e211c29440bb8136386c03f800d1c1a0bdc31c8d87050203dc94480b980c2387a05bc07f001a383431c80b88137115403f800d1c1a0bdc31c8d87050203dca9891bf01fa12042728e1f0136383c049831501ca01a470280bb11ba02da05dc1c5018e384a04dc00d1c1a18e46c3807f05020bdc27280f709021dc431b91bf1c3e115407e81fd0136384c18d80bb018e38143e68091012a381c70c840d0ed650040af86770fda20f415981770941031e18d9531038206f47038e09012206a407240bb801a383404584e50c72361c240807f05ee0a0407b80b780be21dc3c080788137003470681fd0116139431c8d87090201fc17b828101ee017c01095310136449491b913f0aea094c1c381671c09026e27286391b0e120403f800d1c1a0bdc14080212a62071470280b704a61f9c87c878122a2001c0b38575013502de006837d1c19003600683171c260ff403f404385963ec469f400d80d601fc31c8d872a62003470d91111c3202dc70b828b008502de0068e1b00d654c427880e50056194c0574043801a386c035807f2a621254279946301ca383c0308e1f0cf2010c0308e1f09e601fc31c8d870a5e54bc0638d59123d010e0308e0f01ee1bac0be868d1c160a3c495400d80fe0c7c31c8d87016e385c00686370c9a387ca9482fb0dda010c14580f70c72361c0d98035000e00f401d88b71c2a382c416863303fe1ffc12182c90659010e31c8d870f022094021400d816e385c03f831f0c72361ca988edb1c1600ec14381b30f121ffc824800d209e400a006c0b71c2e01fc18f8edb1c1618e46c38287007606cc3c487ff2092387c07b800d0dd603c405d8e0e81e30bd412440bb80d601fc18f86391b0e54c4a3195211b86382205bc6391b0e194c03a407f9c2201fc05b8e0d0616194c05d40b78c72361c14180f11c36384403f806d016e18e46c3953101ea382c1558e0f224e1f7c87c91290f020ab41118e19012a0394187830d1c3e384c2738170844703d470582ab1c1e384405b91270fbe44a487c8781055a088c0788e1b00fe01b431c8d872a62125427181711c260c3407289270c8a192c3488e1f0cf224aa156c1fd0446384403f80e309ee13fc70c8e1f23260ab2155c22301e2386c708807f00da18e46c39531238e0e1490f84f70dd6385470c803d090e448207ac0f11c36384403f806d016e18e46c3953101e9088e0788e1b1c2201fc03680b70c72361ca98827705320a4c7058e0d01eb03d43c090f9266a44e47078e1f09fe471a07ac6391b0e03d48cf40f19c2201fc03680b70c72361ca9880610dfe13c470f91c71c1e0c040788e0d03fa088c13b829904aa382c87c803b0f0248748318e08844754c403f84f101e2383403691c71c1e07f437f80611c3e02dc1a1833d061a0b2470982230fbe44a415682ab1c32381c52794e51071088e31c83891b0d03c6149830b0ca6400a03fc07f0dfe03c47068293291d03c603f86ff05aa385c31c8d8701e238641658e1508fa385c16a807f0dfe03c470c82cb1c2a10240308e1f05c2088a165c4cf0a5503c670b807f00c2387c27686ff05aa02dc31c8d87081a0b2c0788e09067e118c4138223225209dc1a1833d06120b2470781fd0559088e276910528ae07f470582231c1d0cfe31c8d87090614bc2fd8e1c859701fc0308e1f060a385c27686ff05aa02dc31c8d8705c21dc4a97852e80ff0b5470b80b70c72361ca988e1b01ea120427283831c3246bc891884b00fe383c04991c51c1a0b2c37586fb0a2e387c7308305067e487c13e8e0a80ff0a841c18e191c2e18e46c38e1b09020b54a9883911c1a0a4c81e807f238a1a44a5d8e1e872302dc31c8d87235e20b486e83898506449a1c1ce171c36139431c8d87090203d416a80b72a6202548e28e0d07060b2c1c48e0e859702dc31c8d872a620c248e38341068601a416f82771c0a382c1c082ca87130bf4aae438586121dea1c1c2d52a6202548e28e0d1c36385c31c8d870df6387c1828283067f18e46c380f523590b8631c838885ab02dc70b82d528260b2405b82d509c2038c6e883431c3e1bac17082e91c1e382c0fd85bd0cf2117216ac0e301ba035c31c8d872a6209dc14c82931c16383401d85011c3e44e487c87810366476470d41b38902547a05bc0b71c1a0b5470b863b1c3e) (q (ReplayFast.packedGroup 6 0x4708810b1c12003470980e721a2382c01d804d204601c400481e6809b18e46c390d11c1600ec00381c9001638140878e1b038a039c02f827721b252441048e0f0ca2549c89e910c8003003431c8d8700020a1c14080731c1607fc7064001800e039c31c8d870016381470981c500023b147064001801a18e46c380010076382c021c1ff000e033c02140018016381470981c50c72361c02f800701ce000486b40498c72361c01e804c80030034709800b1c0a022c00080091c1e0124705820100e6079c0264073800e033c31c8d8704ee0a041368e0c809b001c073863900e2361a024ce130c72361c004800b1c0a071400380e706fe01fa006ce13009a383400680491c2a00840458e0f040e023470c8007019649c4705800906ee002c70281c501ce18e46c380731c2201fe0ab90e9295501ce00386391b0e0724133828911cd0126006800900020ddc0058e05038a001c07386391b0e0124708810f1c36121c77f807280930034004800b1c0a071400380491cba422a024c377001638146ca86391b0e1e041458048801b002c70281c50c72361c1bb800d0eee3842030c1ff1bd1003e0308877224a441c3c0913f0006003ca24807304b6385424086370bc6385a030c007021e386c0058e0501ce18e46c3808b0012383c0ab921f210a38543c39448809b002c12583988017031c03f90f9000e01340878e1b02ba039c06880cf0c72361c04d83770e9602dc706806104ee0ccc8b080bf1c1e0d5c00583050606387c7098fc107ce1c8c21485911c2d002e05b8e0d00fe43e404d837700c209dc8b08e0f000e013405f815d0e96031c0858e0901ce18e46c3805f04a6002c43b9281037650a2030c0b71c1a18e46c3828300c1031e00392cf0099018605b8e0d01360ddc03f90f9102a001c026810b1c12043c70d80e70c72361c02f806111ce458489e8e0f017e0ebc0638e13037e5314181919b07ca18dc43b8e1f0eba4fa427186851c31031e0ae8007009a042c70483c5036e3da4a8240bf816e383403f90f901360ddc8b08e0f000e013407386391b0e39f47058505150e0c147098e1f0ed64fba05bc09b000e01340859540813754c4010816480ff001c026810f1c36057407386391b0e1e0403f8e0d03921d1c04d8e1d0b16160c70b90c5090202dc28a90d8816f001c026810b1c1201fc9358e0c8137057400386391b0e013403f8e0d03921d1c3c0810f1c36039c06580c90042122c0c194491c16385486881ff071e37a203fc7810c72361c1418061800e01340878e1b02ba039c31c8d87247638742c58e17090201e2026c15d016e38440268e0d05ee18e46c3828102ba15d40308781104a43e403f809b018e09540098464813705742ba80610f02209403f8e11009a383417b86391b0e001c07382812512387c87c8e1b09ca1184009825306ee0df48648e1280ff057431c8d870906161c70e40618c72361c708804d1c1a0a040ae800701ce161c70e848300f101367089531004252540b24043851e09b2006d245000f001c70b84fd000e385c31c8d87001a383403080431c0a0714709953100da38cc70780bf0f0243e409b40438136010c70d804d000e385c036807f001a383417b86391b0e0a04010953102da0ddc05f878121f2458412982591c1e001431b8093291a44ac0728e191c2a0c5419d8e1e817f026c0218e1b000e385c31c8d8700fe003470682810092055204dc0431c36001c70b806d0c72361c03f800d1c1a0a0407b95310136384c7198e0f017e18dc89390f90f0203d42c5916281eb18e46c3807f001a383414080431c3654c40038e1700da026c7098e331c1e02fc31b912721f21e040248e1500c238140e08e070122163c2c280e504ca22a205fc09b1c26010c70d80071c2e18e46c3807f001a38342c28e1d0bc6056a05bc5951c2d026e03080071c2e071412740618086386c02680071c2e01b403f800d1c1a0bdc31c8d87050203dca9880611c1e026c70a803d090e01248d58781011a002c87c8e1904a613dc719837d1c25026e0038e170822018470780930086386c0038e1700da01fca98809b08e238cc072846f1c260c54236409b800e0bfa030c0431c3601340038e1700fe003470682f70c72361c14080f700be54c404581fd071a3b8c8928637231a21ac89e80491c2a104452787ab08e2386470f80e30cf21bb415986bd07ba1eec7094049807a121ca8f404380c2001c70b86391b0e01fc0068e0d050203dc024863720a2385401e8043234620f2021c0071c2e13c4024863708e2101ca5f80431c32387ca98806d016e026c7198e0f0cf2013424e84bb248e16542fc8e30817706f470440498086386470f80071c2e13c4a98806d016e026c7198e0f0cf2003470681fd009a01fc17b86391b0e0a0401091270fbe1f9c894883b10320acc35d83af0dd614ac25d849f0b5e05dc02440b78086386404680071c2e13c4026806d00fe003470682f70c72361c14080f72a6202ec1c680b70c9d02ee03f800d1c1a0bdc07b80431c32023431c8d8700be01340038e17050218dc8288e15007a435a05bc04d00fe003470682f70c72361c14080f7004254c48848377070e470204dce1309e254c40e281bf1c0a38248d8859520c617e47c985e68087001c70b8a4f0c6e00340038e1700fe010c709804d1c1a0bdc07b90790aea) (ReplayFast.packedGroup 6 0x3f67a784c11c8d03de050847281eb00c415f82c5062a4862078c02d0036090a063c69f0d5e494493e40c5a76a1892061c6c50ed9030636486c6817f110c2b840bd87960fda05dc3cb27dd02e617883cd25a6136a05bc4130971026e34e9362811300bc00f8146810f00bc258408183aa065203fc7190e420e7203cc1d10e7e0e7203ac0df04dd01ce63e84871bf9018e34d86010dde3ea4311406180d6018202fc10f20c101362a094d280931a4c9a540458d521bba021c2a7299d00f60198619057a008e255868e804302ac067810321320b02008c4d709ba003e08180aa801b1d54005c7271dc9002638f87170735001ea1383e126c9001636f86e709f61a3a001c4a505d500060028377001238340058e050002001c00190d11c16550c70782932921000e31c80030002003400340058c72000c0008007000a0036708811105f602e2002c0091c1a00040058e05000e032c06486391b0e00840e4800d1c26001470795430602382c70f90d103fe0a3432e838b001d00160068e1300123834002800b1c0a18e46c3800701ce008410380631c0e35dc01a803b1c160a3416f823e801b001c0878e1b00123834002800b1c0a18e46c38001018a030407383070f6e387c038878100223652004c0050016381431c8d870002030400380e7019e0084a9882f7060a0c0c17e8e111c3e384c7078381222a43740048e07078a3acc73e8e0b07aa095c161863707ee1b149264009801638141c0800105fa383c00382f71c22001431c8d8701ce35dc01e803b1c2a487c70540058c72361c37480010c72361c0028e1305f20c1c70881cd1c3d001600080c50c72361c006800523e5000e00080c5000e18e46c3810b1c220bdc17c8e0d1c26000c0068287000a382a001c001000e042c70882f91c260bd470782fb1c3e0bdc70680c10006385c0048781215215d40c083b11c39002602680068007000417c8e1305ea383c17d8e1f05ee3834060800701ce034406486391b0e008432f903507160e4c9bd857522aa42a43c040018016381400380e70c72361c00080c30012000c0398e5c801301e470886391b0e0a040048e0c8007000431c8079000e04440118e191c12010c70b800b1c0a361c0228e0d00061e043d690f920f2293c2ba86372a3622ea011c00b1c0a18e42758022800738240228e0d0016381431c8d8700f2001c0888e110002010c70b80e700e201240018e1520a248cc31b857522ba421445d404580f2384403a80010086385c02f8e0b03fe393c0228e1e80bf18e46c380791c2201d400380e7019e54c4a558781229201fc707840100be384a03fc0750002010c70b86530fb9002603c8e11000218e46c380090d2d01e600080c30016381400380e70c72361c0878e1b00e701cc93740758002010c70b837700ea383403c84e709c6555a03cc00b1c0a001c31c8d871c3639740878e091172384203ac00700e652e470d40738086385c31c8d8709ce387c32f8074808b001c2738e5d2a31010e0058e05000e18e427284ed1c363974011c0451c3d00260ff8007019e09dc137911b0c9a551c70b4005800e033c0ff827704de1d2406580c90c72361c010838b1bd20a2c70a80811c21000600380cb019218e46c3802100020014706800904ee00341c5839305160a247088e0b03fe003e03080811c29003613b800b1c0a001c07380cf0c72361c136827321a6382c1438e11021e042c3298e1b1c12385c01182d28013002c70280430176010c03987890ffe1e044129149001638140e08e0700020014706800f0012384400380211cba01e41c5839300fe385c0438e0b011200347074089800e039c6eb80f10cee1bac3768ddf1c3d021e0038e5d0016381406780cb019218e46c3802103fe018470a8487024a1024a33863708c2387413785752a520ec470f407f800e39740058e050382381c31c8d8700ea109c3304079800e010c03987812292002c70281c11c0e00040028e0d001e002470880cf2a620d14707805f1c160a3c869405f83f645da021c001000a3834007800b1c0a001c07386391b0e017c86b80030076441c70583770085003e010808b0112383c703800d840e018a002c00b1c0a0b840028e0b03f200343c090f90702094a006c0051c1618e46c3803b05c2001c0738070800b003470882e10002002c7028007019e18e46c39531001e00140e081bd1c0e382472e80730f021e2c87c884d00f2385c8df8e1f21921dac1bb83f722c20a4203cc007001638140de8e091cba070470382e10002034406580c90c72361c010842700f201fc70a83390dda04642d8407f80b6104401981f7040609542c98637225501e6003800b1c0a06f47048e5d0c7255446c34073800e002c70281bd1c12013672e80e70c72361ca2480791c2a1fcc2458e1724823872002c00d1c220b840058e05000e039c06886391b0e017c43b912521ae476c3c0913f000a15d403c825508b618dcaa6400f8016381400380e70c72361c0458089017a383c703808721d500360058e05000e039c31c8d87021638240de89408013002c7028007021638240de810f1c36039c06886391b0e017c43b90d70f02000c01e8079169e38542408575245a385a000c00b1c0a001c07380d10c72361c02f8e13038a0004708810f1c36002470683870a0a003c70540098016381431c8d87000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1944303866b0cae0e841779157015119664bf8981262a2612054c3cd07aa15242ea85e322ea12542e8853b094e099ca1b829f218a165430d80a9283a001c1d289ef13d63aac4f446078b52169c3038657938a275c4e889c92736273a328c8670b4e1cf42a4866d0ce6199c2ea85e322ea125430389d513b24c544e94607a99a0eac4c9898f133e07044cd45e3aa02428c0c640c18b52169c2e8873d0a9250dc1ea83cd0fa212ac2ea9501031a0e84391801b0c160dc47e3909905ce029c34680c10a5d16660f18f7a898b1c9c3948af484cf219c2c38585098a16642ea85d10b860f341ea85e30ba61d2c2a4943704ce4f1c2c7853b2a0218548ba4599898a181c2c385d50ba2170c2f185d30e96427c2a494370742194419883a107aa07bc1e8814b079a129c2cd94370cce163ca8093e70fa202a42cc82f100b6137c28186f90cae1a548188a5d14c625f435a8e808caf295c5328a6d22ca1cb446c46518c0e0f44325464fa2ae447ca4984de8c97192434d85288c9326841d589d6898b181c2c385d50ba2170c2f185d30e9613142a483d10c92192c33385290d362cc45e7464b8c920f341d0858f0cea1c7c1ac864b2a064f94a0f8a250d2a2882325c0cf27de508a324c6730b2518561e693c707aa129c25593e70b3202a411882f084cf099c9e38399073e4fbc7ef871f0cc5181e1e683d5098a0f4430a84a70c0d18561e685870baa178c2e9874b0a92199430a86398e3e163a30ac5c307a20e842f184c50a9250dc0de86078ce217ae4c883ab138d178e2e983cd000e219c2d485eb0bc60f549a081e3074a25b22f5c5e3079a0fcc433909f07aa0f441d2814b12da277c2d4813303de3a2a2f1c3d10bc627021f2c3e52429178e43385a907a20f540f789cf07a20f5484f814b079a178c1f985eb07522624338867320621a6c4eb45eba4ca25aa2f1c9c30b7b0e944ed45b192de04cc4fa45998f0a4a341cc45978b2e298434a8a6a8b2f1a6c3498a5e8b2b0a4c94682f08b27288434d8a268b230f541e892972965163e1cf839d2856096229dc32f0666540a29cd2e914ad131684f84c4898f29640f18982898b14e433685390d3a0f541e883cd0b22170c2628bd9151e2f2c5f3842d0b46142c0f185d30ce24f845fa8b0110e221e41ee8833103a124c1458404898b0f3434e853907a21644962873d0a92219c2c386650ce22cfc34e83d5079a2c2c12c835b0e3e53cc2628133130513161ea83d102961a7429d84c710a2163c43782130c6a22fc00084c50bde29622c8cbbb0ce20eac58a458f8ac62014143457787ba42c21b5c80506d514ee2b184c7884a131c31a82ef000114e634e86a107a214a43398a608a53266c1d589d08a332d945fe451782120a7a28ac71b0e425552282c69b29cd04ae095819289ff4e6424644fb8d3e4d8227bc72f0ebd129e25394f485b31a6416c44f18d365322207c1cf081d13ae27d86e489cf150472a4477820611da270c02b1cd1132e3938f5889830d6c9f844a18ea64be224fc751271d126e34f8f1a88db1d4c9d444678d424dda232c359264d1046208841b0ae1118e83c923309b5118602b90b888bf051c0a580591a71117602a841309a61132165c4ef0595115638c926c80e701cc63e848308fe11ec6fa407380e6115424484851bf51156805848b1be101ce039900c88731c5c38f80f688530c5c13944278eae26ea190c3210d661bc220cd3992049102ea0c86f6880317040d684da87f717cc439877f20590f966a2932c878b225c2898792876f10c485343b18d46081493e43979df610bc9be43958d5e0aca1c9c24b0c810e4635792bf25810e3e39387be871b1c9c785438b8b5615ba19dc43106764a721c4d4a51fb215ba1c3c26304ce1b8a1c2c17327710e0e1fe88a6868b0224226433f8e4a180435082051df50cee96a86228673151404493a6865b0fb486a4307814e115a039c07320310c0e2a1930524710c0622482ff889e015426d42fd843a35ca17dc099206e0b72063c325018d0be636882ea85cb1d141cd8909073d0b86392872719310b7e25594d90aa2052402c80511f8d0b5630092c105a751bc8f342c18d1e1a2418a86e685673d8c37740638d5e018a156d24326ce28ba0c1c56b03050aae02c94f6835f166408e81ae85231abc94a946f0c7d0a3615e8210850f0d2c1b542818ce60eac5734265a30e419212cc39d073e0c5c1304257853e094e18b8274849f1c642b3874e8447088c57342498e4e08fe3ab8f7a84470ea45b042158c02085210fc7512761085646988d510fa222c99441fd8b3a353a0fbc6a3043a21f440087110c49079e2d1843125b507962ce92fe83bf0f743b141cd8b0e07420e4c587293507162d0917083831a549e241bf8ea64a420ded29928390086305802301d63f1c100805305ca00820dcc64d290106ce469880b10ca4e7c1db40b789f202da0d4cdf5097e37ca0adc15b02be2cba0c1c05925c2113a0c0c3a913b90286050846e82fb0074016814882f70c5c7f34171819e35f20b6cbc7177a10cc5df415f965a056c2168b2282bb01641b8415ba4aa2cb20abc97f146604cc4e941558eae225a09bc4ef096104b61538048824f048c96e41258cfa203c1da41198b461ca428984310d361fac961907b1e123914466886f2906085410f85390a7607940ef832121e5) (ReplayFast.packedGroup 6 0x1ecc1e589c48fb712ac1dd868c8f9b005c113939d0c2e15423ddc7bb163d1f1627d821d1cee228a1f4c3e90db21db23e0c75514191eee1d48c048f6f185ca3b47b58ba616b217fc2ff21311ece3ab89f08ec31d548204663887615b222ac66b0cca056a1d0c11d02cd06a60d48d8c8567051c2b7422f88fa3e7210ac6052541037629a838e81b711f47a640d98a6a4c6a065c4310c024a74036d2d524e501ae390857080d31a9c27d406790aa1a6c3008ef4802f005c898873f00d201ac22a944f263a4f1c1cf834711f241941d08f690b5623b433986710cd6243c0368729122a23d4485890111fa1d5c34d86010a6a1ccc033406d928a24f449f8935127614d439987250d3618043ab806788622aaa00bc8f1002e19cc47240178f6e23c403387bb0e62005c4b2895b0d3601b43b088d70efe1bc418f8329123a19ac10a895e80db01b403586a70d5e1aac4af950712c1005e06d80d9002e0fe447887bb07c208bc39887b701960ea43d9866b0e761204490892d0d36037435382b2845f01b403580690f690376036806b00d2198c30889290d563e82065c0db01b2005c1fc88f10f761edc06e86e7122a19d41f083a500d601a403387c11286032c14f822f12660c9c76a87a387023e1a065c0db01961e8a3e0c06b0f811eee00b89168f6f23c406d80d9002e0fe406e86710cda19943dd86e70f6e0f8403583a9124a1f063578f9b1d910096212860108b649cc6b591e6802f23c48cb8671121641948cb86710cd623e4036806b00d2009400b83a11ed216ac8d3844f11fa10c448347bb928e0ea449647b7875224ba3dacedf1db11ece035806900ce372c1c08da08f5f376c8e78de28f5b09fc6dd47a387a20d023c0c4590f011e8676f8ed906fa3b32022c69300891e7e30886d125a11e7639292ca8f371c8c1e394b08f2705cc8634791998603b45be478b8d121a3c18a94b08a2b0c4c28a47898ce22bb41d58b5884fb180413e4785a67a4ab210bc21715f5067e0cf8e48833b1e140ce819b1d251e1600081991c8d1dee34d83b982e60ee20cfce37033e066471342d98ff20b62372c6e51c591dde2dd84f9281102f606980bc8ee740bc2b84771a6da50c23b4c3ff08063b522a8c7230a9f15442a780328ecf1db42f4475f8512487230ac69d0c291d1e0e785fc84fb220441a888d0c4e123c13e864089931a7421784c88a4b149438047118c320adc345470d8fba1a2a374c5f50a4d1b961ff83d907fa38f494546e19a42348a1e1c093250d074e0e983c32a0108c66468cd7086233720dec231037a2a82364d35921311b1e4de89bf137226c485789ac8d83185c25786908d7b260c09989d68d77150c2a88148895b035c25685c11fbe1c7434842f5aa0204ac06c84a727d5022e04582f522491ade087852e8d671ca438681a4818b1a8c191821901891a6626d921109ad19e62cf909728b6123232cc69d1169195e3008efa8c7312ac17545d5a9a61c743e741198b4214f48b440a98cf23da405483d507a20f3484f86570c7204642ea865d026619640d087c510ce214c2cd8f528bab07bc0a581e30eaa1ca434c81330d6627c40b985d48d6714dc0f185a30aba216442887c910de06842f985130ce6280a34cca0910ce19cc2cd8a370ce216c434d8a30823318e432b83d5213e19e434c89750eaa25c446f88e10ce6260c338811912f91a661ea86790756259a31cc0a907aa25e484f80a9145a02a433c8639015228341e883d5213e052c33c81330cae078c7b481ef0152351c338867314962414481811914a1195e0548f6907aa19e4524909f12f628bc09987550e520eac433859b1ea6266442986730ce2296432b8a528d2f27144e785a3139119f63aa8757176d0556392869b02a919e61e883d512d60f441e689c301520f4433c8173139919e61e883d5213e02a47b489cf10ce166c4b589cd0ba22722330c7252655197e2d3804c8cbb0eac4c946598756263232bc69b115919464e686398756265a30ac50f0ded181e9f98c4e8bc73b9c17845d58b8639ba2e8d355254a4cb22e1c1d5032103be00c94b4813f03bc04f45bf8c161c8a2d8c51325250bb61ed82ec8b1f023c178430b84de3c0c18582f08a771c7c38e8163025d0bb60b985371022527a118c1bd152108961128231006503a60748f5084cf16c44e1409f897e138c04f41e787b6527a0dec3dd07b62a6a054c5c30ba60f341e883d504ce02a40de909f13ea06f44b789f113e628144fd8751018106f684f875710ce166c0de82ed12ea1ca43ab92831182220442b83ab12e2259c338897d03ce25ea176c7290eae230442b887505da51449968a0f085a287a176ca2f0e521d5c5048a1b0a164a4a0dec96b1392273c4e389c5018339044378727085a142c2d193010be6067c42140a9879a0f441ea82670e7a152443385a70b0e16a40a580c10ca202a433286710dbe17541d081bd05da16fca8087230c5a135c26e80a720c10bb62ea85d104ce15241ea917505da125432c41bd87aa0f342538549286e18e40de42ed87aa07bc1e683f328d6001c71682e705da029c18e950281530f342a4873d07aa0f4413388670b0e030432886070cd617542d485d1074214ec2f191750b1e0fcc24a81ef0b4e052c32c80a9000e38b22c7d437079a18542c740a987aa0f341e8826710ce169c2d480c10e7a)) (q (ReplayFast.packedGroup 6 0x42ec389859b0ab501a621986a1108a46d431585ff164a086c344806917910ade6228c49236a220c42b94ef23d90aa61e98aac81f746cc3db945c81173e4c36587410c221b0c82987770cd24232034c34f0eee1c8a024c06924c6022c6438c41191e320c64582e100920084641853726560e14551845507a60eac5de404980423244459877f112a322c4a7894d191a1aa43ce83211f7e012479e86f1085610dc24c82a901f60adc005408b80d20b841df808b192a4eac1afd32b1969022e1df806924c60d7c17083c7237a327c8de895312aa125c0108659116621a433f88630efe1ab415485b702ee05e42d990270a7e324c2e58c97113a185421a832b0eea022a1e3c3bf00d2498c64e93190a6e0084a778f08877f01a41708c99198632c429b904286bf312c6238c43237a311215bc17702f243ca034c0690eee0be403487770e3a0adc6438c4105c2322c648869b004222d440486890d1e1a9c1508f2f16e60f441ea8bbd154605cc32d42b786be01a429982e100420efc64a8c9f1932326c30082b716ea1e749a784bd0ec10efe50883bf1422141c65b43bf88660084283879d19650ee60168e6a83770084a74406985c201a424a90530e7213e425884210e460d1c1dc81bb190e32446418c8b0a6e1a6c3b043b98e721c8c36892f1215619aca6b41bb86be13e42588421077206ec64f8c991936180415b8b7505c2008434586a71e5d06ee1af82e1004206ec6588cb3275653a215bc3d107aa02a41e441bb85c20adc283853706be13e439c82e1198a0efc0dd8b7c877f12c4210802107a2542c1ea90bb24b6166c1c743b989f212c401882a10d0a42ac84383d507a202a41dc42b78a6e0d7c0108c47189210cc30091b51556220c39a885717ee4af48f64069856e0efc20383c719222dcc34f82e100d10f1e1df840700420f1c1af82e1097e141c64f8b7500d3008444b80688a0f0d7c21994ef262512fe25f8b7c83773304010934f0a1e225c451875b103a1444283853712ba256427d83210d4e42ac1ec86cd00160e140dd90ee897f1a343538cc506be0b840108f2e880f00841e8868f0bfe02a41ea83c9190e31046488c83191632345de8c850a6e1a6c1a587331f010f26170835f079232c464a8cb719464eac29a840687930d7c1708021097e0f246218c9f19362efc6498659069614f494f43c9804214dc2198407189a332c5e583c91955101e010840717922abc09992c8897f0b840108c47193233045e38ca50a6e0f261a592e4877f1844368869080d3228c034868c856f0a8415b82f90e7242ac77386d90d060afc39183d101520f541a383b98772321c6208c9119162ef43bd8aa2877300841e3835f05c20efc1e483b9004214dc21984bf070a313225fc40700420e14624440780421e721e4c021154e2a945598aaf0cb214d46ad43bf877e2ab21e3ccb1192a32dc65993ab0f390ade15083d9056e1ce4a5683d105f20f1c6438c411922322c3bd8bbc878f0b841af83c91962325465b8433078d0f261af82e1077e0f241dccc4307722efa1e4c433078e31341dc8bca878f008445a879d101231249278bc8877f0d7c62383b9178d0ade18982b7057e083c106940a856f0f6415082e100420adc1e88e03153a2a8c5598a8d249e202432c435f8d3a1a84662403d8876110c01e41cd888e41642b8418ba82e04041a0403f8956008c3468611249900863a88a190e724a6c0108753007e32743e087b30b8e32f41e589d5077e0d7a010c73925361ce401087df0185008639c803f0f821ecc2e387eb0792062c85586a7079e0f341e38021039a101c64f41cd807e12fc3ac81cd077e4cb46418b7510e6143c1938f04839b1d645418aa3064e143c94288ab0de5008600b83cf2446182c0e68020897f00fc3858789192e13542ae88550efe13ea1e4c7eb0f82171c01f87b30eb21fec1e683c9177e2a9464c8c9716ea4cb410e8e7710dd0f263ef90ab0d4e1ecc3fd83cd0fd61f042e383c70792101e65f83bf15650f263e085c7007e0f243ac83bf155a1f1454143c9997213545bd81f7114613ea1e3cbc5151a2f2c5a9932d115613ea1dfc70b02661f9a1afc3cf156107360118445057a0efc2a8418b8ed60eeca2f403f8f661f042a183c90ae200fc2238055079e4c141e68443079626ac4b889c50316284201fc7ef002e1f042a183c91e8e1ecc01f860b28224d1c39c8722807f1ecc3e085431e8e0f242b8835f0fe20f3401e8031080e10ec2098411082e0f3c7d585c10b8e07340f78739263a0fa43cd8fcf04ea46cc1a8852728fa00fc4d589c5043a284201fcd491a82359c6b28d611ad235446a584e9097e00fa0c5c21d1a820264503403d802e11343e8818b00790d7e00b87410c221b44391835d06be4d1c72986c1078e17021e4c7c10b8e04c43d987f30ad61fec1e483cb00ae01443f780eb1f8e0f344d587590d650f263e087fb0f661ce47a385430ffe1c8c400818b0b821fbc34387df07911ace4b88a11140e283c4e28099043a078c35948018ea6056450a47ff86be0d440a347fb879e1eca3f9c7b3079e1f042a1856d00b21ecc39c8f470fde1fcc2e0818b08be0564a3d47f3802e150c2b68f47082612ac9a385bf26411fbe3a98a1482b3005c0ac47ed874a27123efc7b307ce1f7c4ee47eb87961eca3f3c55d0fc742cc99647df874a) (q (ReplayFast.packedGroup 6 0xcdc4d5416d879e0084456885303ca0c044b840c58016101c154815f079e0c1c39c93ad05c219cc062816d079a17640bc80ed0d8a1f6c06141798bae0084456875b10a61fe40bc8281054a1094a1c866701ca148c84c84df1f6a0b720b6c673079e05b416d8695195227545588cbd0266078c85b42db8ce60f3c01088ad112e21fc429886f03ca0bb41808a770cce086c6b98aae83cb2f1465784d51ea505b639c93ad1df20f3406183eb0b65057e1548307080e002c0af82f903ca0b6c2e9816c85b71ce42e980c3077603ea0f2c2e1004232e46458bc7155a078c1e38b7d0d4a1e520b6c3b5140d057e1548307080e0b84010867305f203141e382db115a21fc429815f02da199c0f2416da36a35cc10d816c82bf29dc58c815f28a22bca2d9c5b30bc10b7616e8b1c8b670344a0985b2802f005c3b943c3802e0f0a2a7c0170a9d195600b87708c2b005c3c24461802e1182112c017044912b600b84ac824f005c09345ed802e4fd22dcc017222116de00b8de88b67005c6fb4551802e1ae22a5c017240914fe00b8e528a37005c9f54511802e146a283c01727cd138e00b939c89c3005c91a44bf802e138224cc0171d3d125e00b8e3288ab005c7504437802e17b221ac01723b1039600b80e48067005c0194421802e40ba180c1e308410aa639c840700160aa428f85c7086a0d5c1f390ab01864dfca638fcf060110d6183842b8fda2772154c3070856002c2038a11140e0aa421983c90e7200843a7859b260110ae00583cf12e10ae6448888885530aa416d85c7057203ea210c0211ef5101e50b800b05c2284418383cd00421a6c456887f138a26ac1d5821d131e399c3358a12879304cc4e243c7879a002a1dfc6170a950ed650a91bd14190ec62198a0686bf07441ce43318d461a6c5c043078796002a17cc3cf00150bb69968a8c85bb00842ce85350f7e04c45938b2514ee180c3998133207e2bcc1a3837504264de216dc6a323ed07966468cbb03ca329a154c6a10d2a323a152c6a3004222b4784930110fe14d42ab821d17810a065418b531ae22dda005c00b05021ed483242a38c021ccc9d742818b8e002a124c603024b0a9c092422389560be20f3ce4508062332050c28b1b9901261a780a08017002c1708049193206ec3338c9b004219cc58d83d107622dd20ddcbbf0ce60eac58d4049801601240ccc67302ef05dc4e2417985462f12062c179178d01260cc804900160b8406281bb2176166c0f38cb1155232bc0f183d116f21a8c12441e785c228443338a130a6e42ec2cd867303ce05cc4c783d10ba22dec93e936910f5079e339802114ee0f441d88a82837719cc33387bb142206ec60483a9164906ee29b80210c0206ec0b989dd069a1cd438a81e6837729dc1d48a92818b19cc0108c47161e199c62483d107622d9a024c1990092002c2e680c507ae045e00b8e750a3e173c19887010d8a0c1c35840c5802e27c4024800b1cea199c39c85cd0a3e066417083d10ce6284408b8b79155232cc58f8601056e08640628cb5012e1b1490c80f90186137c38081db089e0574750819100b6067a08bc67307a2199c0dd90bb0b3614dc4d5898f1426180428f927d022e03120ddc6670a3e088c0dd8c0905da2aba0ddc537004218040dd834d0e6a226c40683a903ce05cc53b41bb8c022a4c583817324fa031443d809710c616e426d419980160b841e983d5033206ec14086a3043a19cc3338021115a21fc1d58d7316490a8e1d58b20837700845a986670d462f24456887f24fa19cc5794199978e19cc0bcc3ab164505de1d5898e822f220c04b8857218103e638d871f06a6030c843945c81db1a8c34a8b7e811b1844a1d400b94120124170811701da06640058cb1196e2f0c5bc821d0d36008479788b3260e1a9c1908cb48017002c6628b8117961a8c10e8021116622041d58d73165219ac665400b8a6e06eca5489ab0042225c40d88b30fee14dc19387611e5e4d3c046849509c61a9c28190ab07b2101400580f902ee05e4832859b26261094215843709b2025c16d82dd05460a9410e893721e506eea54802116fa2f1c3b08f2f069622d424a86a7101242ac1ec87910552493a0ccca0d142e284417081990d3614dc010838483330f544b840ed87a203b450641358376472a076c13501da2e04351853700420f4c1c28ab281db1a6c29b8021070a066429b83d300421a6c45a8809069a2a0c797876101da40ac353849515620aa6150868c83331a6c29b8021070a008434d8537033242ec2cd83d326262a0c212934f21961d820ccc3d3152504d629b8021198a52a41c282a8822f00846238c45189a14dc34d88b31102045c5da83ab161e04d40998a9d07aa2d9c335821d06bd04d601094ef0f7d045e34d8021112e206c46088570a6e0d8c1e88b671e5e0c9c35390ab07b2101400590650b3615748f69135022e066421b87bd0f5204d2076c6030d361284076903f0d4e38fa143c803050d0d7e7338c4886431fdc440869b2042189415085ff0d150b6618084d68093012450342b7a4fa086419181bb85b22212045c0170b9a195496c40698626083c3bb94ac8093282402482e1142201a4045843306bd022e21986a1237a06ec3338cc880d310cc35087390d8a022c061867307b2076c07d82a106260fc415b806910f6220c4048857076a) (ReplayFast.packedGroup 6 0xdf476e48c99aea3e52117c22f1191237e9d1844e91bb00bc00f814891b325b44c2935d1305233e145828905063d5a465cdc11b8a11e46df48c99192374a454c8a9156523266e684791b9d231e141822f845e121c2408f98845f08bc7d14037807200dc00048c59bb611e46ee48b9a36e22e2236c46d142d22fe243847d1dd122f628986f688471c7c211446d942626ac2368a109087210c5238bfb0249210e29a931b05710e5e2868396824b1a4c52089b113c227dc30286a902490ae642189b714ba0ae44fe42a798be0a9c5c742b9857204b245dc43126063fc245cd2b719a522de3548adc915331346698c0b036632da453cd1f1a16116c65f489f99a6327c6058c4d1f162e0244ec45b0a591bde97a86f683831c940e04891861e1b8a43ccca9193a334469d8cbc90d710c49ba929c90cb290c50a85a114ad0aae02c82ab005e0522426cc81116a40cc9638c2d1a3a31c440b8d2490971c9c45988810862188c3878f089093497466846798a1a10b433c48478aa2141c800484394c2085452e483d95aa05cc68a483b98f2311c631930f18e9202e2a1880b0826170241cc357094e141a417c00b179920b6a768a5a90571a7c414c6af1e5d209e3ab88cc904b0ff4378481f8d561ad461c481d8a4217f240cc3190ed901ae0358374902f0f8c94a44459b6e1104a78823b002d10f61aa83530c6a10f4222803287831c6ca6083c10ed9205655d8ac108b62a92408c0c901aa0d02407c7530c062aaa405c54327f1136683b84d88f2b1e54530480599aa143c6784803887e146a0a1c143027e1542400cd2f1a52479469847ff99fa336432b8c9c8d5b1ab40a446bd8d7a28da3fdc51300891fde2898cda8fe7002c65047ef972a47a463147cfa61625aa369c7cf1dee1b4c6db47ed986a30c461982151841106e239841b0ad90e463968390883f13e420f47eb8d3646d23afc03b0ebd1f9e3a989d4881f043420747df805e4fea28ac00b198d0f061e085148fb715149d343858eae0e120e2c75503891f163509474842b1ccc10a47c1a5de25f23dfc05125d91ef68098fdd0dda405a2f3c5b30bce12ca3ddc431085e286a3dbc7231f9e15a4a2147b58e42151c2a284e306e91ece28c86a316bd1ea6218842f18a1010e54f8adf15322a2c0218ae0817b035405e479b8e424e9c1a9836b017e146a3caca5f26ba298a3c8c53d115d1e2629e83848f0b1aac696477b94c60f844f345898b122ffa3bbce731c5238e4779477598be306467b91e9171d1dce2198fc48ee31d443a98c3c824b0d3409247618eae1d4c63d4741887e00ca38ac1e31cb11c4e3ab875318fd06262a781890b811bce2168ce08dbb0f2c1f946b183fe09ba318c6310d611b560908148825304a41ce46cf8e3e0962143c287115913de1f686cf21a908a62a382288473233c27b4229847208a401946d38c1a183c1b540098e2e1c7c38e8259023a059c06f81d700111b3626f83d301551b2e78193e30d151b0e0b182588013183c1378008856b09bc9f182b48d831d5c63046b98e9650ca359c97f03c62952358c5650e45148e22385508a3b148c28e80e48d5b4284090468592fa288404c89b68cff04cc1c74669a1424f7a2e8c1730ba1196e26186988cb30ffc2f846078062007c121426180fe09822f3c4f90b65178e107868c8b67150ca6c44d5819a03442f244c3819a4dca25fc5430e4512f61f680e488c303c42a94407803e12fa1b5c14506d50fae2f381d50b810d7e1ab928106be426a1e3d4d10add0ed6230857087471d447bd42fb8d4a0bea1b5c14100650cc634e9396865f1304a0343138a6a04cc1b5855c860f53cc2f043018a0e1c8a0d9c3e3113e05cc0d942af8d4633a2124c5a5055d06ee19894a9198904d636986d501c903b630383db27e63032061cee70589002e39c8135001603b418083e71f26030c0bc81bb213e0d5c1f38739256a150c98e90a11de106ee1ab81d903aa426c1d141178e4a3ca2076c00b026a1ce4124830101da150c2ec8117060605dc85d834f0b4e1f4c333814102ce0962076c00b026a0c040dd8a110492045c0768176856f0eac4e240eda1760f4c2cd85a70cce0c4c076872513e20cbc18382b703c608fa19bc86f0be10ade5418ab1056e2aba197c021164254147bd43138e723be406183ef07da16ca183cb7b19760adc65e4301849206044c742498ce604d20ccc3db0491045e09a83d1033103ee23085e281171ce406181db022e1b1477c80c301f60c4c04541178b9a045a17cc5b706e901a6061806901f50bb6a61876c826b419400585ab0b36284450b813512e21c94010869b0b32283a0bac0cf02e90b76197833301c90b6e326864329b90a9606880e103d50a8e0ac8690835306a46c884bd0986363a140c5dd032907961a182f0826b0f3c09a41878956061a09aca17001628440dd89f105020d2c1ea869b0e4a1ce401083ab213e263c5078a0b11f626ac33582a5064e087409a8a13140e0a8c50a85330a7a1bf40f28a0c855308744d542a58042143c9a789aa85030f4c4e241e58fa212ac0c281590f1506ee00581798b5641920b6c3ed0db9057e1e489708017002c20383070375031608080b0801753bc0af83070552101c06285d30bb6002c39c82e1142205b435186950ce605e495789d482f34eb43628ef901860fac07285230e02)))) (q (q (ReplayFast.packedGroup 6 0x1124235890292ab182423a847301c6034401889548a370f4c23586710796146c4b285de8a370f4c23585050796146c01885e70bbd146e2b383d308d60dbc33585050ce20f2c3a68723254616cc2ef446b86de1414335867107a6427c433846b11ba05f430d85808a0b0f4433583cb07a6146c28283750e421c6c38f835306aa1d3c4a080df01c606349a8890f0ae216b24c2c725130a24ca282c3cb0ce219ac2828add13592b7e33583cb13592b76338850508920f2c1e9866b0a36001c481c52707e6240c01784730b5a0ab497e49038b5a0ab40a4804b120514161e583d307a219c4335851b000e0fcc2f28505028a149c56e8031247e11cc3d1860895bb05040a2868329f21a444a0836b019e038c2579067121e1822341c1590d06024c47a47a38986419a28dc3d10cd60f2c20e846b87a619c41e583f30cd6427c00385e50a4e11ac905850503de231c7e8446b8892149c1f986090a35107652785e3083a11ac160420781c6034447e8341040e0a7a3b4cadd0ed2100c3d14add9d820e047924ad99f663dbc1688e5a953b24ec54e895506320a7a556d0b50bf91e3e517878f14911bce92f86f28937281c51b849b135d2aa67ff9007090237ba31ec6010c7a35ac3124aa798be33ec67b8d7b171d22fe45f8cff25752a9667a8cfb0d5e33e2211c72108452a8e11b80ea8aaf22cc9808f091102155a49ac61701eb03d449a4aa198e60f6c6174a9f8582038c4a0493b819e034437346838dbe056434180d51275257630b895c953b0c3c1a049bb85361822153c725054d252e5fd94fe917f341c6808d04912b1d448ce483b9982331428a821f180d2006315894b1cce10cc11847f385c2326c64f87f3043e300a3f7c8bf045d1f5e62f8abf19f633bc0d98c188efb1c943308cfd2596340a3bacde51cb63afc8d245619bde3fdc243900683f714644dd8a9301da16243928431236a220c43f88570ac21c2c45640779e86100c7ea403b807601dc3c187d704423aec0fd8f970fba3ee2096cba3190222b444b875b1166222c4698813112a1dd43be8cc11986311c5be812d19891df628c86df07e61fb4400883b0fde47a42cf8ba70efa402254dd37920f61eac49484310c0233f254ccd8105c234dc2448d788fff1c94456937920f621fc98c87fe9527307c1ee83e117f12a463d989dd0b112a3e7768b7c854f1c9c6b782a719ed2a361c78f531c992a1e06093791251030639288ad10fe1eac6b9860315b234743ff80c119c9261639388051afd1ea607685190b1226143d44a838e2e257204cc7510eae350c5508c5901322dc247cc68f11f21a22512c0eb0a7e1e2a503c725140b1c9c51849fba4c2158c51b48d99c5a23644c045e583de1c943e08d5289ab27cc2f284d501c625524f9c0df019a25524f8c71d29f210824f5c6a313bb18043d545938b261a743508a6093771a6c3508c1319d60f8c62b42b9947e0ae453049ad85c214123d4c6010c46195c21887a907b6303a4c2c88116a125ee8028ded09023ff24b2d3210b65258e42593791469258602f9061053e033c7bf495fa0f614624a3c0cf04e9240e4818dec8a37149c1f980ed140e28242878a1108663fca1a8c3510a3603d44a347ab8e4a4bda2f1c4710f56293c07185e28ee70b840108a090a1e26ac5088a070ee625c24aed3ed0d11256e017893e92b30fcc0cd81bd0c11255e6f6847d1ff925561a094ea92a7193434549519f7a0a7a4a7c0070c1125367988f430dda3cfa348c475281e1a424a5c62b1ae610cc67344af895e16ca4a4c69f0d3626da4a3c71f126a146a4a2c7550eae319a4a1c7550eae31aa4a0c2bf11f924fe25794f2872b1cb41ca493da9f2195249dc61711ea41fc373493589521a3a499c7250e4e33e23c2c6a90f0924c667c8f531a2924be3ab8c788d4b1a9434f869d0d362e12352c92f174a1a94670492f8d421a8c5c4492d91fa2e8a495c69f0d462982494ccc31992333c8978cd0893b127400a492798aa304466f8b851f16338a492cc89192d247648e8ba4924330ac6378d17173a3d7c68d491d923a30d2379c6f319f1247e21784311705227e44f8cce923b34cc67c8d2f1f1631da48ccf1902b1245e08184dc813f027c14482831eb524566c482830eed027e6e2827b1ba50106020809e91db23b448a848909163f6a48acde1090a376a476c8ed1bc524465308431146d240e80284871fe91916322858091bf016c46f46098c12240c23e84871ff518267f98de509023fba0cdcdab1b1211f471780010c12066c73c490fa1e20b02485cd9b1d6211f475a4909890e12047eb49079b32367a482ceb928fe3aba304ce8d08fa3a3a004c609001113264db89bd099226b2287ca17140e143c50749039bce11e46f542a3a94e0a8a463c90314b2143450f4691a0f21a423d3d0791d3a1e9a45fc3811b4622fc6d48da488db11b450a48b9845e09fc4638ddd1fc211e46ed484991722122481c50b0a26289a480c449089e104c90c86170d1e0c541e582be8a0b285c5098a190d5e1412151c52b09ea16e406b82a28d233a74348450593e228444ee8a170a0a2862188c3111d7523f6002868a91f30c5415f48f58d161a3404a815891e3016422748eda9aa3faa473c96312a2252449889191296255a472c63311bd2386470827f0506378a470cdd505163e3a464c8c90702) (q (ReplayFast.packedGroup 6 0xec7b486710cd60f2c1e883d30132083c1ba87210e361d3c0618309062a04140f6431597560dd41aa806b0dbe17d419d83f309be36b4a4e8e2d130625f4716850515b21b1a184c20f06ea00ec7b4871b0e9e0f2c1e8866b0ce201ac19d83f30629083e04c803b1ed20f2c1e883d309a6083c5d590b5083a13ba107c3cb07a219ac338803b1ed2134c19d809907e62554a5f820f0bf61d3c54c872b09d60c2409644eb9fde37942418ff486131b7c10f8431117e4022107c66b00763da41e883cb07e60f4c33884d306762554a5f809904ee14e43a78719247a13cc0be89f30bd21704871817d058a1b7c275820f0612087c2188f1710862b4a275c17d058a13aa29cc3d107960fcc335803b1ed219c4269833b062b17d44aa430995b21dd2107c9af13ea28e46bd8a34813300ec7b486710cd60f2c1e883d304ee19dc107837500d60d1c38d871f06a61d3c4a0859b01be505c0f08309175617d404c42f38b723ce204cc33b07e6037c06781eb1c5a0bcc26f809909ea14e418a894d0b7225f4282c4310a0916e62018fca8a7338b429c8a8512463eb42018f2c8a733a9c7b78e5b1f5e3eca282cac1158a205416a44f592662b6c56a8ac3159618048fc4309953a1c3414f420f80763da4338866b07960fcc1e883d306de134c19d820f061213be025814920ce048ca6c93b286130c2485a8a4f222e012c5d58f690ce217f426f874d053a1b5434384eb0d8e0c9c7b04309809624ec833420f9ed20cec1f9895509de13d43468fbd041e0c2414f44f5953a13d430c82c089df0fcc7b4833b12aa001427784d50e2e17d43a744eb937a244456c44d58d1613547de852b021e0a7a26ac68b1f7a1dcc14f433b8a32162454987b31296180419d40058d02001454e44d38b56224a250c44710050016275800504ba084221ec93511e1107626f88dd26b50c762b5911715590bd63da8570843f122423d8de683e33cec2018fcc80ef037c2f4404583f6146c14f403b87960f441e9803b04260dcc1138237046a011478c8077058a19ac0f882f5043e0fcc15386df1746320448e883b154e24842d187c1258d087e5d18c81153507c600b8421213e10942b7859b000e0fcc2f28ba3190222cc44b888d11a607c441d87950fd907c61f985e5190222cc44086291cca180469a8539109a24a203bc04500760db411a8237044e0dcc1e883d3079619ac0f8807706e206ce227871701e901de109807700420b840dd883b116622040d98fc7001e42620d9c8a91cce2abc6248c09196606cc666407784260bd409283f31376554c00794711f8e033c49d810f021a042463681911282066c2ff80770f561f5c5688ad7152e2b54393821e80ef11ac03b8ad115ae1abc56a42f581da14642c48a930f6635cc218895f11061d443858857262e2a820f8c3d10076089c0228f19046a0dcc1e987db09c6427c0c4c5df09560624a0d865a808b00ec11b822704260f2c1f983d107a6149c352804519020b1433586df05ea07c42248985150e247441d8921154e144c493842d1fe507c61e583d307a200ec11b804506e6089c11a836d0cd607c4077844d08423f3c3a6856e85eb2a4428c41f1a612149c2b887e5002e15142a385410326035c0f888e723fa0a6c4ac404587a200ec11b86a507a64c242938235044e0dcc10983cb07e619ac0218045000e02644c288ad10fe04944dd883b10021fca092c5e3083a185c348404593e215c2021c44d293214fc30b8a9e8077010c78c812506ea1c7c21e87d9024a0dd40218f190f3619ac36f871b0e420f2c1e880c319020d541a983f307a62e8c28282a70e9e166c01d806f17560a7414a831d0942109402787e905ea14fc71684db115a225c28188331146124c5588ab3008a2aba250c4df09ba554c08485b8807704941ba871b00863c643cd87d90cd61b7c1e583f307a60f4464085050e42030c1538ba306aa0d4c1b182770942227c42488971eee37bc7dc88a3266600ea250c4a1190214143a78ba3116a40cc4f9818d07e607bc2d684d522ea134c46c44a1990214143a78ba3190222d481983f3174632044b084a08a0b4a6c28247d9824a0dd41a9871f00863c641e883d307960d443d1866b0f7f2a744a0868b282e25423d1cbab009e01eca38456190962b0a235c69b0d462a2a0a8d2f309b9049633581250ac2010c1e583d107a619c40be88dd0b5a23c428d89f30bbe1d3c0a8871926a104962b0866b00860f2c1f983d107a61b4c0a2814108d61b7c3d1800708da1efc9e0856b0bbe16cc69f8aa912f6219469085a1024a29123dfc3f312aa1ea6aa9941a88d73c640ac846b0f460a7ca0b84c306811dcea0b81fa8ac319ac1b7804307a20f4c1e5909f0ce21cf40ae88dd02fa158430d87230daa15243df45618a3605f416f84d48a372eac85a84de8a0b03b428c8a930f66212a235c7dd123223d418c88fc83f74c8c1a0810f09bd010e1e883d3079619c4335850503f60dd4390871b06aa11ac3528c8107e6149c3d48985116a202481984490e9e527402184a10ee5010e0f783f31756482c71681ef0dbe0fcc0218981116e01da250c59b0dbe158445f884b0f2a279a235c5710fb25214a7985de83f719ac28283d10ce21a9429383cb07e604c4235851b03f62614481889f10f226ac41d88490941240e1e983cb0cd619c4098851b03f6) (ReplayFast.packedGroup 6 0xcc2cd825301f210947d584a1092a00d402786a50016149c4f9829f118e063418f941500760e2434580e70d4e1bd445188a506e2210441984c9092601c43c190e5027600041688ea2827704ec71a884488a3033406885e0871307bc263884513050dc645188a510fa20cc31584a509190bd60cd87ef12d901a6017836f005e0d4c38f871b0e420f44401836d0f161a2c03586d721e100be034802f035341942e385ac826f08d47dd845100561dca034c02f00d205040a28739071101a6338802f0a86256c1ba87e5046a1132017c069005e237483783d1026205f409b883b0e721c8c2ff880320ca166c00594770d1a1a9c35281b30352298492f86231106215c4fd41b38eaa1d5c385894518a60dc462e41a983521c9442587c51e5e2e0a0d4ca210a1a281479e4069805e05040a280690cb639ec8324069805e05140a090650e72159c2d5872302b2034ca7d92b4805f0f4433b827706ea084c1138237046a4c2442687450eea200c03485c305ea42ec6d3829b051e16b40d9800b05ca0e6c19785cf005e17fc0d4822f8eaa1d5c4fc41a98b5a1a940d4822e88cf2b3c5618ab908ce2b52117c7ab14c106a62cd87ab144214340d4819b159a2afc395931283530a940f585fb0962039c11789051bb206a43c0925885eb21341ba8237051e0b94013949905e921361e88375261208d411b8213053621348328da7036616b42cd800b0b8617dc0cd897312f225f42338974909b0dd4147817903de419439c81c90b861c34a7d88f311c6388447b470d86ea08d411383d10f6a04bc3864849839204ba40cce2f1d0a0002129c27504a62062422c19d1e01210e1f882ec9077510c5514803857e421c06f80e30db21d9a3dbd4ad25a61db2337c01f003a1b6436b82bf09621a3a287c8c70a1d081e1a782370fa62a8c30587b70e8a0164337922307a65114108843f06d6243c0689067040d2006390871b0f16171ca57412780b2182c9119357212a049c51247fd8e860dd439085d30f16176c87847bf80321efa343c14502821a1a3f9c19b11c51fb63a282e50fd3428419747db8c364ac23ecc62b0d46189c30089b88c2f08d4113834f0e9624f41cf839b0c2e058c05e84e28a7f1134a4c853f12b91cae2168431156d0aee1a783d3073e462c39542118fa605040a28159069e0f4c1e5854312b60dac12f8211057650948a181d907311f5ea12910328591efe015844f287103d60ac80f5006507d67de9087282a07d41cc47b3828a050432d41378d8a04dc03487010e2e5054a2e413780d204dc541479581a602f4a7c8167285912be7a387f1095e0daa395c34f07361f4c1e591790e551dd63a283ed22b11dce113854f127e138a3b4c7510eae1c2c62c837118c11cae1cf81f583ea0a7a386c15900664204344868f0db20afa363c7230ae2105c30d46878d0e186c01987230ad250e2348d3b3043d0be63da80170e46428417c468788764204008465b8e8a14e60ac872329ba097c21043899e8e0e2216fc34f05be12ac1ba822711f21c7438b87d1056214e4a16463f8c0218fa160c501058117b65b48b9127922e4a2dcc46b0d361a8c0b98b9a8a7352b401f45258d4a225a277c4ef0d361a8c5b744ef96da1a7c63b44eb9a321a7c5ce40698d8a01a226ad32129b510769f4852487631c94a74438982b212fa06dcdb1239a121c06d437188664b5c42243158ad60c5202ec0c9020201742f643418ea2212a19dcac908b62b4218ed43905e90b16027901a855728241d88a10800b19cc00242a78d461a6c5d041cb83960e2210fc74703d617f2102c92b129226f20f6c06b0ae2089c11a89f081331864341403ba82e0d02002c3d1007619ac04c80050ce20494236412d8b560aaa092c67107a20f2c092812d0e9e1c6438d856f03d904b60928f690ce20f441e585ab089204b40f6c375046a06ca096c3d107961c8438d871f06a60c72092c37303d900161e580990cd600ec338800506e608144d6400581320f44338866b08da02641e8867103760f2c076866b00760fcc1e981250e9e1c6438d872b0ada0dd41708005052a0a740fa911721fe1da460640058e9e1c5c38d87bf040e0b04002868b09aa3ef415d85fd20ae0a7a092c03b0b5619c456f80998cd600ec1e583f307a202641098227046e08d41b6841d024a32045d182c51ed20cec153821f06e21cac3a68a9b0259087e1e583d10cd6026411b841d00763da419d83f309d60a6c6d3821e89d719ac6d683cb0cd6026411b803b07a210747b4833b07e613ba092c41d01320db411a8237044e19ac01d83cb07e60f4409281b31ed20cec29c829b043f13ac10f89568a730f2c1f9809907a2089c3358125046e08d41b6841d036600ec7b4833b09df17d44dd44a5947e116c52e443d8bfe1eaa0d9c3710366112220ec09906e600ec184c5ab0ff908162d58572818714fc26d409987960f44335867100763da418483750e420e2c19d80990e361c7c1a98449063a0fcc06182a717463204212820505710c763c58941094a12ac03b4309807619ac04c867103da0c2218ac8dd11e10c261e88ba3079632047b4842505721c94102c205041d0ae615c8a5e841f3fa48da8a6483db19c41e883cb03da10f422441ed8ce20f441e983cb0b560c743a7871703da05c447e905712a107b62fe84f30582411c26793208133))) (q (ReplayFast.packedGroup 6 0x10c04c40f988b618f2060c54f017a4f6a043cf47000a1dcc1084077805e001403b80c1010e05f407c867111ba186c25b86731ed20f4435290ad026231b485d93fd0b3614cc1c788bf14621df439287ff0c3e04ea091c00506e60aea07cc08706e6021c0608077005e001446e817d1ed219cc1e88671215a04c43a58c6d057607d413180710bc642ec2ff859b052a03e434684b101c20fdc09187250e4e179461b8a628247149c3528131089222cc440812306e20aaa07cc5ff0a4e1124353904b02761c9407c82e08277149c35284490a4a2304459886f10ae220409181a924be04ec15541a98a4e11243e08931144203e47288cb882474c04311820e810f03043388449005e001403b874b18da0f441a787d3042608d43398f69010e42ec5c381ef0a4e0a3c14d87ff073e0e6c3e0858b07b2298c06d892905c22a3c66040c1a13e01da04cc34f0fa6089c11b823505f101de0178005013201dc06080358e7e19c41a7817d006903060178005217616ac2ef4077805e00141a787d30e7e0a3c1cf839b03ae0fdc07180768133048c1b9802f000a0f4409180c10132007400f81f50ce61cfc15d8263035251dc34641a98a021b9a04cc02f000a048c060834f07a219cc39f82bb04c601c404c811d024f50941ce4123805e00141a787d3046a021e39f828f073e0e6c08a81d707ee038c18d88f5010e1a32060c673005e010c0a2800502821e540ac8005069e0f44038873f065d01c612f82631281010e00283d1040e1f4c113823503da14fc021402f87a219cc0174069844e1b1a017c02f0e860e240388b870ce2419484f800b0892149c2cd8069069e174c63480c10d5a05f446e804b0c3616041b840c180e200bc338909f00d2174c25a8c690712149c224800b170e03043e94069805e427c33880710e86174c03483730d5a05f407ec04b016501a61c4802f0a4e427c3388449001601c45c38c69096a01a4060c2132612030407cc1ef14421f04530850d01fa3d22034c02f0e86170c03883890ce2427c2ba837506a6094c059806f22ae31a4832859b00162e1c0348c6914c2497c0d4406983de149c03487250e4e03e2034d0650b36149441888c700d212444668f3d0926067c13c877681671d0c12989f3053e176c4488e4b0ed901c601785d300e20d3c0178389040e427c0f790650b36176c1df84710166112400585270fa6084c98482990536174c2e182d080e300bc1cb90650b36176c03885d3016723742388131005e049c25880b30e1206ca05ac11d04c902ce098802f024e112400583890a4e1a943a183710096052436a9067024617fc06794b10d1a1a9c05a80b30276497c311888310ae21d42b1932d19e502d60f78a210f82298405a850d1ab90dc60f780db0f821acc19f884b143501c601785d3045e0e240f7802f072e049c29380710e4a1c9c49980f986e220146ae4071805e1d0c1c48397024e170c2ed90650b3607bc005807122ae0a7414d83750e421c7c3c587b709621a2c00f86a70db2419c06683f10d4a1b9405a80b381f21582038c02f07120e5c09385c30bb641942cd81ef0892002c293807104264c2414c836d02220efc23880b280e300bc3a18389072e049c2e181ef0892002c29383750e421c7c1a983550f1627cc129905302ca01c2093c743046e182c55181270ff90e5e84f802e87133da401743718e4a1c9c97d8abe85a30444059420f99f233c44028abf1b064a4a0d4c84b0ef902ce0cd80db08ce02cc289850d156904ee07c87550e121d5c3e28c5281f31c944258f2f1e7a2e0c99c8b8c816b1a9429288a3016a34646708ad50e2a2e9205ac6ef1e5e02c62898b9c809f179c84085b2805f013c01780b120ca1ce42e385ad0bce16cc1b790808163013c017867120ca171c2d687e50bb25284405404f805e013c0f780b107a20d3c05a90ad0ce219cc8328da70fda149c14a8293001616b42b580db0222231c05940ef8e8a0316881839c816b02c41a7802f0fa608dc14787ec8163013c7b980b1009e07bc0a286710ce641946d38527001615ac228906701b6231c1e880b388060ffc7f080b50c1102c60278f7307a2013c0f786710ce6419439c8da70392002c29385c308a202c40598227051e0a6c17a949901de0db42db40b38e7219cc1e8837506a6094c035920f053e27cc05a92b4809f00bc33881790e72013c1a787ed04be0a3c01a8374809f1ce4832859b0ce2002c0bc8449005e19cc9318da718d207242fa804f02fa1ab4129804b0fde277c42589e6809f41942fb85f50392170c338800b02f211246d383d1009e4c24147829b05e9013e1e88671001600bc33982b902f21eec931820f110620dc83287390bee17d40e485c30b3611246d38375068e0d4c129807100de455c2498819009e14344b94071853e031417a403591ba1f6a017c02f06de00d40d480351ee600bc09583d1006a0d541a7816906a61c6c1298071046e4c248328da70536112400585f70bea0bd2038c02f06a60d3c38d825307a2200c09580f9006a0d540b4871f068e1c843c588010d16025482980eb0db21b5c33780b320ca002c2cd85f70bea173c92682f52a6a01bc02786e500d325f44bf89730c020e5a027c94309ea1bcc40c4035805e0d541a783530e3e1c6c390827706c6155403485c712b63d1c25781ef07a20db41b7806b29e6) (q (ReplayFast.packedGroup 6 0x3c83286731ed200bc49a85d30b863c6427183510a9a212201ac3d1001e1cf43398f69005e0dd41a985d3006a02cc2ed85dd1756210c81d80cf0a5d00d61e8800f20ca1cf433986711ed2427c2e98205005e3c641ba835505020d4c129871f0e4207bc2cd800b126a03d43c587a30f6e0a7c34590c90076062c02e822f084a081a007c3cb07a6003c01b8039008600d404b40438e7e0d3c1e88671005e05040d49406807300d401b873f0ce6003c0178f190132025a01ac00f006e0f4439f834f0ce619c401790bb0b3616ac034807f026200d4096817d00861ab4299805109be1374281849508da2e8c01c8c81013a212c45f88691a0500e66408ba3071e00e203fc73f069e19c43e9828f0fd201fa034c671006e42ec2d5834f001e1fb42e3828f006a1f4a01bc00520ca00dc2d6800f000a00dc39c90650ce200bc2e385f500d204b435688dd00a21362034c00f000a19cc2e38c6920ca19c41e88ba3006e166c00580690426258c15c4069800a41942fa85cd0b8e00bc1e887390ce20dd41a980692076094c00f91570156040414f4069a0ee17d416c4037801e001439c90651cf600dc83285670ce20c540a2802f07a205e439c86730a360dcc1b786870e46082c022829f019e017c3664037805e19c43cd87b500d1003e0078037010e025e2d690ba801f00bc01b80870e7e19cc1a78f19001e05040a28538801f021c339802f006e3c641e88935001e1f4c11382350312138a01bc00f010e1cfc1a790bb0b5600dc0918263012d027634d8725119a212c45a8327206617b204bc127023a440a01ccaa5093500de007808707a200bc3398671217616ac16f8c6d024a50e42cd873f126a11cc1a787d3042608d4147829b09c60e7c197839b056205842ff93ef03d602ac01b81bb05c21eac0dd8cc516fa330441481b2806f066c01b846b0c4a220c42b803915864e2456740398a0a41f201bcad7157e2b445448ad50e4e20aa00ac69f1e5d003e83282110b5a08440438673069e00bc78c87b3010e19cc01782111e3241942aa859b0ce2002c6d3834f0eea0f4449a873f0cee09dc1b187d3063a1ed4109823505320a3c14d84e31cda1094391839f0736044c0eb85ff05621f4411b86a70dae1a0407280e7016207bc007803924a6131a007c0150c4e21f44518883106e1f1c39284bb0272250c04b8503001e124c2468037114e1034274849d034620fc3cb88b1013a1a8c949409789b6025c0d1c943047e1eac277846b0b72068a11fc2a70f5504e634d83270dde144c09c42378d1a13e42f041398e4a2e5c5cf875529d102c60f787c1046e02c401ccf231e5636bc744845900721e9409c40b1864e02c45cc8b9515122db43c98b9c846f31dc695883d1a22116c77e40b1864e02c2108c02f010e0d3c3ba81791c76173c28886710016369c39f867307a208443e9815d0a3607ec26f812b22a6100c06d4211805e19c4113823505320a6c48084df2622083e06d840302573f84051c9091189021e1e88086812b02aca384087805e24d400290650ce2002c39c8673010e1c8438f836f0f16025427c84ab0f6e1e6c1a8812b0d1616b436c90c920ca17dc2cd85cf0bea039405184df084a08141178207840e38b44c1897f0f3a25f2103ca07041e53a44258a32810f0014339802f0ce2021c00c94391e3205e42274087800a1ce48328673005e021c2d68207028205142b389190e45081e00290650b5a072439c8673005e19c418e83750e1a109410982270b86081c843803e840f41942cd800b04221794102820713fa294c3e0823e84230814103820f93fa0f6c4f342078fb221ec42d907b0eae1c2c4ff81f5a17e27da043c0050e7200bc33881790b8e07d41b9815d02fa41bc043851b04a61c8c26e84df053e1a042a541f5800a1ce42e385c320ca17dc0bc81c90ce2002c6d3867306ea089c11a829b09c62404401812f040a281c38e868b0d4e1b640fa83f1019a02ac0cd896f130625a43ab8f2e83eb41942fa80db07fe18220f6c51109b504ee002874b069e1f4c09d8227046a24f438e86830a7606440ebc1612a1906a612f868680d301a41ba40118caa00cc07a92a3082e004209bc53b0ca9045669388ac81834314129408797564c8c028829f128e02aa017c3d3005d01fe39f828f280d01de28687f6805f0f2c0174043a9b24a8c391402f80ee00bc002834f0e7e010c04381a900e3048c13190bb284a013e2c387e0808700bc002873f0ce201dc1a7804300e2013c03f82350d5901fe03b802f000a1cfc1a7804300e2013c33882bb04be098c35688dd0036186c3919425220601fa038c0050e7e0d3c3e98227046a0a3c060839f0e460ac4a3c4043805e01dc0218373022a001439f8673069e0f4415d826300e250941ce811d0fad045600285431e8e256c0a084e30421010e03b802f000a0d3c39f80f707a219c433986a50fa6010c1098227046a4c2409b90bb0b360a3c14d80c1073e0e6c391815305620f649f781150bfe12b476881d70c4a21ec3d5885b0ea21d5c382870b0af631920ebc1b303ae43fc3938703104633b20ebc72f0e5a343a0d9c51503362b5a0d4c005069e3fe42a487d3044e08dc09d8669254653ca09dc0051e261f4c11a874b069e185c3e6826302c650943f04087805e00143a58077069e3d1c09d8141028a021c027413b800a) (ReplayFast.packedGroup 6 0x1faa154c7510d3614d433f869b082e11ac4b88e6707aa0aa2250ca190196291a24ec6010aaa187450b891114de275c52287510e5a14d442584cb040a0d2c1e68a0286e329a45098a6706df1d4422c4365899647b41b288551102189a1b3c61d093a12843a8836f06e2283c218836686df155450b891114b20dbc52244a194b60dc4537449d94aa0dc453340238e7e19cc011874f0cd616ac5048a33145628dc20b8a38804719ac33984910046177a24dc417147912465048a33145e123651b82e11471008e33586730e7e18740118491091a282c50c8239142d1236246833f0cae10bc3a88883106e296c8128a4689231c945348a5514461d44350889710de284c28585ef0b422902246ca27143a105c51440238a86008c3e8871f09860744830839d007a42f2236c7331fe235ac9874419a8da085211cc7250d3608e21e0c42f0832195a1b8c3c108620dc2235c87b10fa40cc45182f482ab18040aa44678696203a1a8c3511105118e29a859f263511867b184fa88b31a6c42544518ea21b0221ec69b0a2617bc45586ee883f1d5c1e2440d8ea245c21e0c0210c3a002c34d8725078222cc45a840d0efe40cc17a8cac882f1a6c0fd888d1116235c45282f485cf21bc469835e80bb3f1c2559099014e0b9caa9805c881b008430e800b0d361c9429a87330472089c5e643c1994e0f0466643db8a2639dc7e442f985f21fea1e0c59d0635089e3008226872f125499d43838e5a1abc45983831e410e263a886af1e790d9e3f5887d114621ec819869b06ce0bd468643678fd6220c42b887b110e180439285350b3e1ccc0fd87790abe0d9c5f443718d361c94036879d118222b442b887f06e21c3c9394371a62e156c2ce8ca686df168c396845b214d0d7e32c876286bb1c94a74875100420aac5fa435190ae157a1a2d07908c6137217ac6af05e90c862d0831a863b13fc3f5431b8e5e1d449b58f7a85ff155c384870b1d0e18a217ec7250c46189c3ac8365104101b6384870b004201b498b42ab8b460bf48da870b0556220a17ec72526020da42ab42398ea21abc11c42f9a6be085217ac82525290b8628984f0854f3de47be8481119508c63a282a6841718741188433041507562e085e08047364c01187d1098607541e142df8cc241eca7489d5043a2ea216dc54326a102fe05f814885b30ffc3b1407d80fa1f4a168c21d271507de2a181f680af015c12342c18e8a0f9c1af411da61a0474a0341f790fa07dc98f91a0857f0f3c4e142bb90fa21442ad85630e1e46a215cc6a70641092e125839e8557215c98b42458052006412242a787ce4a0214dc0930b1d010e30e86270c56180434d8042826b04d4001418785821a220c2c543030e12ac37e87d1030a05646c987650f150806100829e851f0af447e428da4321a2c15e803284f312a4227426780624b7a132c4ab29b5098e15e868a844f089c7c0403b8d4600ea01ec543007a4262017c725112e39dc33e821d005d097e25582fe849b1d443aa8b44847f015c917814683470d740d142378ea224ba11ac0a907ad089e1b287aa8423173c02890d50b9a12f2106c75113b9081e10394731405082e2178c9a840f299c17e89bc83f718045d641e59312274c93e89a483af1eec15541bb8e121da20d9c1090a5506a62b783c7068a15b2022c6010089068e30c828c831708341e041898e3a107a0b1c5450cc505863a482da82ab1c945554149810e485a08cc755023105161868db482870a3c2ca413b832e099a09cc4f30bf904de38e81430ae104b638e86ce824f150421f86b9088e10fc4234125a9b61fc469c84130bcd03d62a180f5097d048e9e791030731044e946940d073503f63ab8b1681eb54049a840ed89560b046c940e7a2fe03a205ac94b01da116c2c440b3a3da514457c40b1811e03249e6409d8772431204cc58d073d025e049808f019203540f24095805200ac30d4087800a48e203fc51103da10dc2fe40718c0e1182034c3ef0979017634680518db21b5c072404b8b46212a022c735049a513493e404399ce1a846954035806a2aec29e8abc807708643d540378a6e2d0201ac5370a6a2b1a017c7550eae2daa002c66b000900461ba8723042610f2002c3d307960012007c2a709d500160088035000a0d3c017800f0e7a01c2017d09f001d004601a8005069e0f4400786731ed219c4017813b0fa6089c11a86691e32004201ac00f20ca427c01a817d006e0f441a78775057e00bc33885d311ba0c54098859b00161cf43398f69286a146c0fd803b00a2010c356403b8ba6137426f84950a0641947b4909f040a166c01d4043826207bc0a486d502c650b43b5868d092a08141078503007700ec4a1893322e2296201dc78f117a17bc7d3832710de2da40aa8b8e806f00d41b983d1001e427c01a817d0e7a19cc338803701fa1ab201bc00f20ca427c01a817d0e7a094c05a88dd0ce20c547b481ef001619cc2f1803700960a7c02f87ef0073542406d4037805e003c3398f69012a033c0224035801e19cc7b48671005e0f4401a834f0fa6174c2e18227046a3c6409b8010806b0f440078f6920ca07bc2cd909f0ce2002c39e8673006a084c11a828f053600dc2e985dd0b0e36b42e18843019e418405582f5084a281c6348ba3007229842ab8a36807341ec3e092c714a500de01a823507a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c1e587d322960c5420382070b5a05f411385d30c8a176c1f783ed210e538c844823101ca245c293415182fa01d603a94032552501a03ac39d073601d41d040bb804602ec1e580948177008c19e82130e7e18741308217001e0d3c3e9813122961d3c2cd83150cea101c10385ad0c8a089c05d932f02a2137c11881bb124a4c0464b426180460cf4109873f0e4a187404a834f0fa604c48a5874f0b360c5433a8407040e16b4322822701764cbc0a884df046206ec4d582192a0a2ca41988b1882a30544293423183de04ac06d82852a09089e39f839d0736191c2c6420786d6093c23241f588620bfa0e0c69b0d462bc20dfc999132a26744c783c1132105ce39f8261073104ce4c4899312ce263c4cf81331175050e7b2828b1b7d03be07788cf0f5a36e2077c28504f60a246e4409585a2261c10d89a4811302242084093805a0d6407740238e7e19cc01180d501a60324047802b004e00640148091000a18740df8f690e9e19ac88e90670b5605342278093012a0f340a1804b07ee002c2fb83d50fe5025630e8023037e19ac0028673005200ac0138019223a1cfc3a785ab0126025406490671ed203544088247053e05cc2e382ed0aa64e320b9c023003206fc3398005005219ac0158027223a1cfc3a785ab01263da40fa40938c3a0064015844f004e053406480d520ce024c0148e3b054605cc47d8ed307aa23ac47781d7048e087415341bf8cd6008c069873f01ae009c00c8091000a18740df80b10e9e3a0c0c1814d266e17820dfc0230ce6032401580270032001430e81470382419473d906127fe419c0df800a838339c401141bf889e3b4c03641738192006483380d5004e024c71d82a300da23ea06cc17328a901b6485890680974f4c971403d8b5642ea011c673004600f47b4804b20ca427c2cd861d00161c942cb80d9037e10c442581c100da295a0dfca2f037e28d2025c03d1ed219cc011866b000a1c9430e8597213e012c06c820700420e0c50c420b9146234c17a4207840e0aac218835c840f28e41708a2e81b3285c51b81c114d500f6011803d040e05e430e800b0cd641942cd82c10ce600142cb823105b603642e3820a81b328cc53280d91481082e3008725044e27245158a3513ea082c51642db8e4a18744eb8a45146e29ac5338a0312221ccc29a8466840f00f43358023058219cc0028206841714f41a586a90e662272103d0650c3a002c2cd87250b2e082c1188207078a28f420c8a5684631d5c3a98a00840f18742cb872513ae29643898599040e0f544c1420b94aa299c3b083c4807b008c39f8673007a1d3c33585ab03eb1c9430e859705b61d440fa8897116a08c445188d3111e180c33086ab0dde0bd433d84252196082a16dca47143229bc51c80cb14d1092e1ee84608463290c5328417142907d650b8a45146e29ac2368a66807b00f42ef41d98e7e1c74390832e834307440ec82da807b19cc002803d0cd60d9c248403d8c3a19cc01185970e4a00f40d08a151416286439786ab1129068630e86730b2e1c9433581a103ea1fac2128d390b3608c412581bf8ea606fc20192c68497290c18d8a6c8463126c52d41f590f611ac4438a6d042a291a0d0ca6914ca29545208513007f1cbc251403d8c3a165c3928a1714de29141908a588047008c01e909f1ed21874005866b20ca166c33985d3000a1c9430e81f503421a6c1188431145e00fc51642318fd61e7444187550e16215c51693171491068652c8a371222294498991ed040a21641e683d50f92280c35e81a1130507d65338a33149a1a6c9c3403f8eaa0f1201ec61d0046002c33590650b3619cc01e85550b5a00fc0fa85c7044f10c43f5888310ae47b48528a3a83eb1a6c21893130b8e293201fc43114ce4294522403d804619ac002803f0d3600f40bc8a331456272439985c7044e28b201ec02320ca1a6c335861d0016166c33980050e4a01e40fa89cf147a1ccc01e8a49044f14f43aa8226807b18740058a3d08b61ccc83285ad0b361cfc2ec803d084a10bc1188a1e807b150c300861d0fd60c7443d85030a1e221c01e84ab0fa2190420081d12a02092a0fac69b0c3a002c39283c50eae1c2c289843d0bde1a9c43890ab10be0f9c0fa4231a1323f1c081906080f341942cd8a550a260f143ab89ff079e0f3435983fb137100fe30e8023001619ac832859b0ce600143928a3714ce275c52281790c02296401f8425085e289c03c8231040a0f3402e8a0314a20d2c08c40798eaa1d5c5288a030a861f441ab83e700f108c63998725044e225c29e886f0d92294201fc673004605e452c861d001619ac5338a4508b61ccc300800513ae369c8328725046208142c983cd07aa280c0f784c706963d1408c81830aca110c21d8a511d1e141c3e883690eea01e478f82e3007d08c6300872529d246d43ab887b1406221c1c9823085770f540c242a988d61faa011c67300463da400287250cd6427c02582a905761a6c15583718ea20e0a1aec7510f390aae50c89d914b610c415542bb8552187450b8a6f13ae2964488872d06ba168c15d820511a60f342bb8a0286cb14dc1b242a9945e1234504404b94d229545098a670ea21a6c0258a3280471cfc339800500461d3c335859b05510d461a887ea85530dc424e84a1094a0aa420b89c4894b1a6c505846b0862) (ReplayFast.packedGroup 6 0x1c9442588c110ae057c54642a393ea25d43c48a2a8167003c01180b307a2187433a81c113421cfc3a785ab069e18747b483d30796166c39282a3006e0a9c00584310ab62154440862b24e6084c2ff87d30e4604842038552854f093413e42a3966a29ec5998b110a7a0e12059c00f05460f54007873f0e9e187401185ab0b361c9410686510c96264c4c7875508621ec405942a38e7e1d3c2d5859b0046070432889930eaa09f6425898e841b02ec4b341f58d360dc20efd29d08b61ccc0fa40e7a5aa4a72007c0e7001e1cfc3a780a90b5906fe784870f022d039e07383d1001d039e00780230c3a077c832800b213e166c0dd83cd041a13dc3338da701ce0eac4e583d503de06ec30e800b13a61f3c22d83c1138e193c6d9828905163c7c1748f3281cf26241ea9505213e199c0f781bb132a369c30e800b05921c944ce898d037e180422d83c10696193c08c8db3132e039c2ec85d71c86029c072420d8e4a18743258649041a0eac130c41f138508361e287571319077e007820d079a098401182270e7e199c3a7859b213e0eac4e581df03420f5407ac12d01ea037ca12817283bf27144e989c3139a077c8ad93dc84c30f34011822703762624011909f0e7e199c118874f0b36265413081a107aa04b4a8280f51a9a037c1ec817284c31d44392899d131a265c173860106961e42118c72d0e5e2d0a106c023041a089e4d183ab13b1083639f929b0419086e1d59348841b008c0dd861d0c96089c84f80230c3a192c0dd872507560c6c4e541f584fa21520f2c1e50432087457b8af523222bf20f2c16104362d545ad919116ad05865758aef23222ba207cc34f07a605441ba80c781e20256a0390cf0d620e7406f8166801f025439f802301f20d3c007874f0cce166c06381610b5a283c51789b514aa10c43518d731106215c8f68a491ff2161c09641618cce008c30e909f02c226d452a8a5b0d460832063c09501f2003c33380c703ca00844d589eb1425079639f874f0b36079435189af137210c4300862707a6220c4b48875265907962d6859b079607942e9822f109607d20f2c1e5086211440fac9dd1465031e04a80f9001e031c39f874f0cce008c30e83d3213e05842cd81f50d4626fc4b489b90e5a078c1e58d4d07ba26a20b0c667069e13dc0b080f10d620b920face7711a621bc2cd8231064607d4a4382d9291107d61a78e7710ba206c2cd840507b20e740fa81530e0e1c3c300857b148108c64df835f136107d61a7839d03420f2c63687aa818f008c063899883cb1c9417f845120f5031e01183d32a0a008c15180c682c305043e940c78e7e1d3c2cd81f4801f0254011861d02c20794118800f141e296451789b5065210c49dd862b110a1fe481082a1018e296c3098674818f1a9c06386ab14aa539452b42318e4a18741028231142e28dc48885a305fd08c630e82050e4a08c4005802104c108c619483da83cb058404a802303ca41942cd81c10461079601189990382264c4c789a30b460d020b0c0f9012a008c30e83d302c241942cd86750c26187400582051cee21bc451932d13064d144b441618046025407c81610c3a07940078a5914b626d43a883290e4a127c81c87ab002a295c15085ff28090796011816107a61c9430e820503ca008450b8261943226ac24f88b3002a0ae450a41e58c3a081439281e5064639dc40d88a3268a29bc263840507ba0f2c50141e5937a26fc194928e82c30f4c1a787250c3a0704a8281e520ca002c1e5859b0cea058485583d903ee2d245768b13064e109a0fbc9a112ce26343ab85b083cb07944cc41f59cee0cda0f2c1c10e4a263c4d089a3130e144c3a8934e81f3025439f802303ee1d3c2cd80f903ca0aac3518725075627140fa89c883cb0a8c13040f98e7e199c3a780230c3a090484f80f905561a8c153800b1b4e0eac19189cb13a60794399860108b621ec7b38887241645f432042ab87562692153c59b004606ec39283ab139607944ec887b0ea240cc2cc81df057e02ea07cd09f00461874153800b05461cfc333874f0b36008c4ca8989133a1ccc3008d7301f2116c43d86a71012216c44390d50c820f641f3898d0afa5154904924e854f008c0dd822705471a8c4c34227a13e1cfc3a7859b0046089a0fbc023012a187432581f704c2192419e861d04820ca41d58d63138a272434b845884c306ec11889930b46263a118c725132607d44c741f7804619240dd861d0c960cf412080950e4a08c4005851303ee0ca46b188cc83ef08c484f80230c9206ec30e800b0c96144c39289951312261c0e2902d132e07dc4514231812a427c0118649067a06ec30e824104620ca41d589c50a26130c8308f6a8463008c0dd8231049f26542d0898e8463008c30e864b0376089e3928217932a0c6c4d141bba9c2266205dc3ab12d5025639f80230c3a084c05d874f0b36199c04a834f07961f4c1e983150282169c0be81bb09ee09bc103c587073d06ee0dd817d22961a8c3108987050a09ec1448dcd2426376a0ddc1310e4a06ec01089ab0eb608643e49505165629dc58781a507ba0b5c21341bb837608644d78341137d03f63a880fc8377264c4c68431288d05061a7873f0e9e16b403ac0750282093c8629406817702ec1e980958046025205dc0bb20ca008c19e82130e7e18740058675012a)) (q (ReplayFast.packedGroup 6 0x1d4444b815f04162faa06ec6730342003c02480790e7e1d3c3358a61147e40c4102859b01ba298c5188535071e003c3aa85c7149503763a888b3116a03743bf903305ea33d20d0c03d00f1067e21290ca82e71cb46a641678a260e220b0c1630baa08a4a6941378d3e1c9c46088611d59047634f8f0d26dd03f62f78d45258102ee357853080f301e405d8177026606ec05f864920ca166c289813680f302ec832859b017e003c338820514a629840058079213e01241e287550ba6292a03cc0bb001e19c405f820500f20f3c5308a530016144c4e889b713fa0c9c394882680f319ac6d39065001e19c451f80bf14c2294c005859b03de1f0408e92c71aae116c03c40bb801e058429480bb213e19940dd814302ee04cc05f8649044e144c34f875126a60e244ce40bb82c204cc05f8649037602ec0a180fc827f0a9c4c940fd81f205dc34f82270ea24d4c10b40bb801e05842948665017e02ec0b0800f0a52059c09f80fc826f1a7c19386f681fb1cfc05f81610176003c294813701fa003c29481730e420d642b683c70e8105ce25f85de826f148c09b40fd8e7e023431a8095219a1c8407e413f8ab204fc6db87df0bbd059e39f860b02ce02343a741678c16059c39f80eb219a05cc0ec83b482e707fc36541678e7e00b436584c082c319c4335800f017e2984531820513a2057e394837114b903d65088a3f14ba0be452f40bf801e19cc3368528817702ec33280be8133026419740bf817e02ec33881ba817f02fc113820d0c921d44099869f01ea427c0a181770b6205160bb86970b4619720a1c727054e1312099c2ab130d03d605f820d03c602fc32480f5067a052c0f782ad0b5a3a546af8f372a260c9410b40f58e7e177c0d0854301ea04b498e40f58e7e068407a40fd839a141a07cc21b049d02fe33880bb801e14a4529866b001e08143e081ef017602fc84f8049029640c46a380f914c603f4519837119f102fe1ab800f0f8207bc39f80f7023a04cc39f80be82671d446ab802114d2116c689411d8e5235545f58bdd08b62f1a07ec5a3142103e653092c7142102ee102873f001e1f0411b80bb0e5202fe94d8f7a81772fbc5e38bed17d62ee428983dd072902c63088fbd12a5025e591819b14fd023639f808b888e159421f830080fb1abc69840498e4e1ca45ea402f880e0daa011c541017e4e92008c7490239003e0078027003200a4011861d002200bc8b6807c805f1cfc93f8f47213e00ba008c00f0192008c00c90f701ae0354069808f0056009c01480910e7e1874122801100923da40b3874f0b5611bc227814d11fe0adc218808b0cce09bc0b980ef028a06dc3f9408b848a032400c90f701aa025c1a182ab1236050a024c0110c3a008c00782450192006487b80d3011e009c0488049029a07cc05880bb033e0a246c44049a13e003c7a3802f81ae034c2f04011801e008c474400f8e7e008c30e800f1ed21d3c2d58011009200bc01b86670b8e02341e883d30796166c30e820501f210c40eb8a1713562864045849f142903e639282ff037e08643a8875716e1023600780111ed21cfc30e80230e9e16ac01780370b8e199c0248a3707a20f4c1e589af12ea0864046402f8092003c39f874f0b56166c7b4802f0cce0a9c15b84310756272c0ef89d2805f003c39f874f0022012430e8023056e16ac15384310c96166c0178751037d023622887250c3a26bc51c8325093e0bec51a808b14350126007873f0e9e16ac2cd8f69004618740248667006e03e41ea820d1326263c4ce8995011a10c430085350e66215442b888105fa262207cc0230e7e003c7b4874f0b560124333859b1326263c4ce8431130e1a8c8da887b10b63ab44ca408d8862514494e8af68117129c045404980221cfc007874f0b56008c02485c707a2166c0e083cb011a264a059c73f0c861934197408d81fa09f2045c5f504bd0126007873f0e9e008c00885ab0b3619244c9898f06de00be2e3822680231cfc007874f0b563da4011861d0022199c01b802f01160adc024859b0862156c427885b0ca20eac4e593dd13a5022e30e80230e7e003c7b4874f0b5600443338037054e00ba01bc3d101f100be39f800f0022199c3a785ab0b363da4011861d005e00dc059800b0862156c42a8881011a022c1ea8132811b05840f2927b011902ce0078f6900461cfc0088667005e00dc3a7859b049a19444c7899d044e10c430082310ab60d944278af710b64f72046cafd23422bba017c73f0e9e16ac01189928023003c059801107a2008c324800f1ed202cc008802f0e7e1d3c2cd83d5004619443aa869b02bd012629b8535147500be007873f0e9e16ac15340118e7e1d3c30e80230cea16ac2cd8f69005e09040088a171a1210c42ad885511023e0c4de401180460d3c30e83cb0022002c2e6804900e231a422c40718da20232008c69b18da212c00885371419004630e838f02620dd4038801084830f4c1e58725146e1a6c5168755054500be39f874f0b56166c7b480230c3a090415586490ca2192c10c8755054e14dc1e7802f044e002c435843113963a1c8d0402f8556127c19282190e4a00bc42587ab2072228c50a85ff0542501437842a787562722120c0230c3a090439f874f0b563da40a582ab0c92192c19e80bb04320c9474c83ab1392272c43583c882bf) (q (ReplayFast.packedGroup 6 0x1c841e8866707a60f2c041911f0c9e007c03584b329e6031a038c1b900ed008e06985cd0b86002c19e80712266008c0458095016e1a64067826d01dd025619e820e8117423c91684d680e3173400580710046022c1a280b10f3d008e19e84490046025c095865301dd01c60059207223e193c03881c1012a26044be846312e9031e832859b0cca002c31b80c681a7200ca7140c7867a1d74102822f140e20b41e289a1098e26f4530809704323c72062c69b022902fe06780cd07e102f62d585a9000a166c4c78995131a264c3ab83d1130e02f44d086670cda26748c8899a817b116409b899b016719944ce409b8772080a04bc329064626f204aca3f145628ec52191bd1439023e85585cf00a102365828b0c8117171c81d40899bce11fc6f5407782f642aa030c00507a20c0a02ec08502125192029c30d2155008e4c9898f132a167c011404f88525204855404b9b1206742408daa805f2a0453a8a7d14e229e475e8a72804708bc4ca8997134226444c9853d0135005e0448472802300b400d8246801f1c9416f400980220024332800e80130d3c002800901ae035406980c9004e400c8a180bd0e8a419410382e48023003c3328009017e003c91180d701aa034c06486e3002207341a18649002e3da40dd81f30a5e05dc28980230d52244a011cfed08063d5200bc009017e004432481cd0192006406b80d301aa400c047802b004e024480891fd03ca012c0ec805d263a0fdc8328e7b02ee0534045845b0bee36ac0db88e2802319c4007c009001e2432004c009002e00443a5874f005e191c2bf93fc802f0024008874b069e1d3c103800900221d2c00b804f07a6427c0be80050e9e0d3c011404f869e00141ba822d047a07fc32a401780221d2c3a78017005f00443a58009069e081a00bc0110e96005c84f874f00120014008834f07a605f4011d403009d005e008874b00120d3c002800f07a60f2c1ba83d10046181c7b4874f03de42449538017073e0ac42c1858b0292014c04b891512f9005e0078009000a0d3c508837521220f4c0088f6903de1d2c3a783cb22de433c02987e10562162c0cd897c8023005c33380110cca005a008c00907a6002400b8749069e01dc8328061002200bc20386470b5a1c8c2e3906e80c301dc0078009000a005c1a780b321560fb400583cb20ca1d241ba83d101e2451c1718607280e01848b786470ca6014c391818909ba1ba4046803d0b8e154a046c7c103de036a03bc00f0012005c3a4834f00ee04c4008802f07a228c41e5874f046e191c058859b0e462e8c299838e805f005c004834f002209a401740778012001400b8749069e0f2c1ba83d101e2501c13594250189005e00483d3011a002403b80050e7e005c1a7815080ef1cfc0468009069e00141ba862f012a0cbc8678076802f001401e81410e7e0d3c1ba822d047a005c318874e811b01d40044079800a19d203ac34f000a1cfc01b8075069e00141ba83d1018d017638b812c801303e403c80a900f20f5439f80090e9e04cc336803d00f201740f281cd0c9205dc09f845b011a173c07581df037e012c1f680dd0b9e17d426f84d7014e13e407240eb80ba07340f2845b0e66002401e813f0e7e1d3c2cd8425214d023602e81e5001200f409f8535039a05dc22d8733041a050c099866d0c92052c39f874f0b3601e411387510d5e4294212842d03be17ac1e6808d042608ec31780eb02260f64a018f21065e1a4c1a38507028a0c4c4ea4113879a0e741cc835b107209bc177819302e20d146d540eb83ca054c9db408d8c6a03ac2ff871f025a10e436f852d022607447e18f151d6e0ecc09d4009826619b403c80a90e7e1d3c03c81330012077c307820b011a4d5a105c07902660024a7885ac838320646d58479033b0674780819d1c6a39fa0dfd40327c642aa0a2c7a70952108a004c00901f31994099400980ba07343248009037e022e0dd814502ee144c2d6906501fa089a004c05d039a19240bb81bb0a261cfc09980790382427c07c80fd044e41940458571001216420ffc71d0c1a1d2c28386c30065077e307822b0c69070638e9297084106fe0548078826706fc02ec07901520172094c22505e10176339805c81171d14316808a81eb1cb4148405d8ce2017203bc1290e45017603c83d5001e017451f803d146214d43358a5d0e7e1d3c2cd90310aba213c42d80771d5a145203bc00f0e7e1d3c2cd8a3f007a28c429a90310aba213c8198a5d2582298202ec07907aa19c402e81ef001e294c5308a3f0f8204cc0e0875d0cd6149c28a8a5d1b4e01dc22d8f4c80bb19c403c800f14a628fc3e081330382294c3e08a610016144c2f98871106628fc0f790650b5a19ac19c847314ba116c80f8f4d084a554c3cc805d01e907060078a6314a629842f8886d20664b043358a5c8267168450840dd8cf217aa03cc1df00f2171c06e81df0e8a01e43a781c102ee3da40f28665039a04cc336864902f204fc2cd86510eaa04da0f2c9950756272a0efc1c101ba01e41138133007a19b43a88665027e192434f8e4111a64b040e6c99d0756274a0e0c0dd037f003c29441a18b4a049c12440dd8ce203720afd15b2581037603c8f6901ba068400780490ce619ac5308a3f1462057c28a83cf0e7e1d3c2cd800f136e29744fe8757026d057e007820514c2) (ReplayFast.packedGroup 6 0x1d444ea819f042a181444488af00120de44e04119939204744e889c5023205dc9cd89d6823b02a4a6689d902ee275c3a889a50cca274c33886af023a26220b6c9cf138e1a84392850b213e4d242064153827a274c4e8815313b21d444e386a10e4a271421794e8827b19ac06340338b5604f401980bb8cca274a019c9cb0e5e23bc0b6816329a617542a38033134a1a7c05d416d93961cbc4e3869d017504f6477873d0a82197c12484e7138e10fc31686650c2a1a744e989c3072a0f8c0d089c082333da44e7401782ca031a001c0030d3604642cd85ab138a005c4e4834113b1046609e811882cb19ac4e9413d8ea21d544ec85c7139904660a09033001241944e0921513b1005e34d80170356274a00bc5cb139605944e240038e721d3c4e786eb0b36005c0cb81190006271c28789c5250a10bc34d886f10e221cc43e884110661dfc31584cd09264d142054119802e1a6c1e7813c802f1a6c39289c5139e1f3c2cd851304c20fec1e689a480071a6c0d7800313a6273c392811913860f3c4b587cf03de41942cd85a7138a005c4e585b108b6355a08cc69b035e000c4e989cf0012270439c8757069a1d3c300869b0e4a23bc2cd85a7138a272c08c85b1034d000e0b690650da2088c00185a70bc2076c85541af8d361c944ea87e7001227040d789cf20ca166c4e285b112d60f541e789a513864d148f48809114106be4ea869b0356274c354811682a7054c4e989c70d4206ae0bc816c82a71ce431b89c70d421d3c2d5815282cb05940bc89c8834f25ac15d89cc834b06ac3e8419fa52a51bc10a40cb947629345168a510196292a0cdc12d000a272a063c009018d066600489d303270e944f44189801210aa08dc11b13d905fe2d187e3262d045e0bd86950c061d4c3928869022e067c79e417b93ae05de00489c1075219cc4c4413d827a270a0b6c66513a227244e2843102da272c2e585d30d2e4c4c4e6416d8cca27444e289c90b3e05dc2e389cd0eaa11640b64177938a27244e7939b02db199c4eb41539392274c0a989cb138a0596770919082a727242e585d3139a1d544e28697109504f634b89c50eae533444b88ad10a6228c0b28153139e27244e5929d027905964e78757299a1f3c7bd41538d2e53344e789c9075e08d43ab89c5112e228c425813d93a20f544d293450cda275a079c009183103a6018801f048d02b60a980ad015603a409e898b02ca2322074c0ad015641941e58153011a03a46f6915f1192262a074c0ad015641941e58153011a3e540748fd301e64f62074d0650796054c0468131015a02ac18f816d03ba48940bf88c91dba3c3c53990fb080a421440d87870f8603a40d2416d82a641941e5808d015a0d8c0558f951e8205b472f80e90f0e201c0bb88c9075905de832808d015a397c1588f17234a219c16491831fb105b68b393231eea0b24188875e81e703cc17b922502fe3b748f88f0e82d30f4419e416590ce05a20a9c0ad0156054c470918127b1054e8b980ab02a6375414483731eb9054e13d828306e6371a0a2cc3f18761aa461e40ada0ca02b208fc3cf07e502ae83280ab015b1b7406340ab82da0594a48906502a602ac1e5808d1f6e0f444c340ab82a605b40b2949120ca2c0c0558fb702f60bc43a788670e321cec0dc827104e6402400e8711019e038c0a28b4d07aa1c0405684d10a3e047a055c16520ca02340bb815302da0594a4883cf079a05ec00e82cd01561d3c067873b04e505ee57183a515c905de82e827082cb05b40b2828b0512054c7b6416da0ba49e20b2c16520ba09c4139801d019e43da0b2cde3050a371c0a9d05d24ed031e9c980c682a3002460b83a507522f4c0028b36828b1abc3558b4a828714043b59400823f0fac2ef40918b5e12e202cc0590122069c08f84e124790506392869b116904fe39c8fe70ed904ee1d28af482670974129412f892e0f0c3b3412d801227841d4899481eb133c82382cb0a4e48fc224949920ea2bfa044c97b01ea022208dc3a513ad045638e871f025d044e2b5942080931c9402440f9803a52da07ac48b09063fea075c5af0bbd035672b81b6808f285c07580d5008d03c635787312066221c94a837d0c7d03563948009074a0eac58386710cd6002c6038c0903ea3032023c009004224dc49c8baf07522bcc07883e10e6203e45e380d50d3619ac5e486af23ca1804897839508d646d423088d511ae236c07a804711161dfc1bd838103f2094411091e70de2226c3ea840909ca100c19588770ede046c0e340f980122ebc1d4867115e503c6338882e81d7002400280eb03022c1a075c0050752263a06ec5410b4e1cf499b856f087e4ffc0d740d780120fca06ac7250e522f1a069c5410a86034c2b985ab27a241aa069c5650fe9031e4e083a9131102f62e685cf02da0392058c1b107ad02560048bae806708ec115803281170dfc7114077810a020c066801b02c9008e1e5807107a2199c33283d320ca0dd439083470e3e0d5401180bd00ee42ac96881db09fa52f42c2830680ef1a9c3688ba31316267c4c689870332266a011c3750e3e1c8483283cb00e20f44333833d07a603bc011807721564b440ed81d309fa52f42c281d480470f44333833d079601c4077922106ea0d4c390866507a61ce41c58f690b8e524c01140778db61b44910837506aa)))) (q (q (ReplayFast.packedGroup 6 0x4c80a86c502861bec7f983fd1fb5004e27683050c761afc44c9123227e11a4009825b0752095206ec5a101b9028e7b480a311da1d3c39d94bf059e1eba051cf69000a1d3405180e701da3d947b5847d1ece438407bc0ef007d03b600285f5025600240768f8d050601fa076c65324ed039e3a680a30bea3782051cf69000a028c0768dbb01ce369a076c4871eca03b41b680f681db0014073c6650c0e495a06bc725244d032e06b80cb000503662d58aff0a86069413240d7800a01fc00483a913b5032e00485bc8173000c053c00500fd023e4f2867129bd014608e80e702a601441e680d70cd60f3409b8f6907b20f542e3822f0d361874394817920ca166c065875b1096204c4fa80d912e901460a980e71ed2187407687390b8e05e483290ab27021efc2e785f70bea19ac16e8051228e0bbc81d8111011d01462e782dd0b8e02e48ab80a7053e01440728387026503b61e6866b00120d8c09b800703324e44076929481730bc405c8521025d039e0b080e71ed226c2073c13702a618741028165135e039c21891b50cd626e20b2c13702a626f430e82050e5216ac33590bb1372269c1a4816510f646d4212889282cb1ccc300888703f626fc2e389b30eaa4efa0b0c07f00120e9c4d3415386c600ca09bc13702a601fa09bc0050311049e0eb903081fb03bc03f40b38c5a048203fc15f007f0f4c0598667133a263c004804d1326259c01f899b00fe268c07e89991ed226542cf919081fb00fc4cd85a3232226542e989970a6e05fa03fc98b007e266c0268993086202cc3a8807f07622654351816480ff00fc4cd807f07c22664a8281fc816701344c9803f133626840598999131e168c8b5898e816700fc4cd89a10d3601344c987250166268c3a888c110ae263c94e8f69132902ce02689a1007e266c34d8993131e00fc4cd87250b8e265c3aa88c110ae4a742e58994809b00244c78967007e266c392804d13421a6c05989a320ca05e42cd8999079607da059c751007e266c4d0869b131e1c9484f8995016626642d5905e816716842d8404d9316263c01f899b213e199c4ca899d08b601344d183e100fe2664a8285a102e501360bc804f2936369c0f795051d860e04793403f816600fc4c780fd1346171c4cb8755009a265433689a102f2264c2cf815f07a204dc4c340fd809a2654397866d134219944ce86af02be19b44d083d10796261c125898c809b00fc33689a111d203f42a085a5009a172c12484e7131e26444d1843f0a1a1a7439e86650c5a267430a8395131a0f8c0d0898a81fb264c393866d1342059c01f8665133a19b44d085cb06e2268a01fc0fd007e16b40b08999131e19942cd89930e4e049c0b3c69f02cb02a44c341278a2626741c489a3078a174c3aa899681fb05840b28999131e00fc4c985a30cca263c28980fd133900fe0b0803f1346049c4c789990166037628980fc807f23a406e8995007e058206ec5a70cca037201fc66502ce0f541e98739131e266428980030e5200fc0e289970aea1bac09388e9133a369c22d82f9133e06142938d8522e1059e39c8127131e26644b390650b4e26540b0803f2a0a07bc332899d1b4e116c6aa8d570b6100fe474869d0d261a7c4c8899f130e182c01f41278b36059c0b240dda66e049c06e4167931e26642d089950cbe264433689a10d3a05b400186650e52059c4ce416d931e26642d089950cbe264433689a10d3a143c29383d32a0a07bc6ae81670165059683289a280ff1d4403f8991067e263a03fc07f08b6263a03fc75d11d21ccc31b857502ca05c4152851f1da2073c2f48499043e01fc255841c82cb147c2fe898f0b3616ac1db899282c7199c03a41618cda26820afc00927a9054e0048180826b00249a0411d80124e4a08cc05b11c9045e336800a81db180434d86af11a6235446b887d11161dfc3f591e708f21bba05dc361077d0176848914b0fa5016600480be807f16442224003804a274400b800302f500ce33980c6804b19c40634017802e427c0bb89d7006600949a689ce804b05dc4eb8025131200fc4e880330a06276400b85ab0e8e17f41c889d30e76271402e850d138e058c05d842501da47ec57f854300b217043e8849508a62752076c9d913a205dc4eb802513120e444e988ef01a204d44ea86ab022d02ee039856d1a720fd201fc0330a06005c0bb89d70cca2714289850d139e271c2d585fd088217540b193ff11a201ca019c9d9002e05dc4eb803f13a200cc33289cf0176274a01fc025131205dc4eb89d9007e2754076839113a500fe0bb89d70d36276401f89ca81db04640bb89d70d3627644e5872f01da273c9a485310d4e18e41758397139903b639d80ec8233271430e801713b2054c0b6402582ca005c84f89d9138a05dc4eb8025139e144c05dd34901f900964e2801702ee275c4ec85ab0176274433589d301da1c6439e856d004a272a076d27f002d02ee00b85ab138a05dc4eb89d911de00cc0b0850d138d005e4e280bb13a227644e480ed138e10cc0bb89d70a1a018c00b40bb817603b44e3817713ae2714286869d299a0e244ec40ed93b205dc4eb8119138a03b44e889c91dc20dba076c1191392271477089cb0a6a533433289d301da272c0bb89d713b227340af93dc81db27144e58177023a182c076411d93a627640bb89d70e5e) (q (ReplayFast.packedGroup 6 0x1c400a83cb006d005600a8f6904ee002489980852442447c8a59091240e524c06683d300f207044b6403787a2024c01b80ef00c20d8c00a8f6903361d7400483f304ee504c19e866708ea001c4f4845b010d00de03080151ed2024c13b80890b56023c3ae821300720f440278da7006d013e1098667009d00de0278099002a19b40048037117210c4216851f1821026600483f30dfe253a027c009009e09dc19e83290145024e00a8f6904ee02242d5874d00c21d4400480930cce013c7b4874d0b56024c332808f0b36002404bc45913cd024e004927704e251ac00e820907a60ee435d8374811301843ae800907e60d8c00a8f69033609dc3a787190e76024c2b693c1000e27a4044845b081e021c93c81f0812700543a7873b0e360d8c7b4819b04ee0024047859f015602b4470837500720f446d380730dfe0cf2043cde705063e42030c00900c20eac00140158756000c004801500c3002c4f74015810e1d4400a827700120184333866d00120f444f389e90076269a043c75d00e30eac00b4015810e01c43328015075609dc00480c713d2002c4f780dd213e066a00ac07104ee0024332808f0e4e031c4f4800b13de1d44357801507a2269a047c00913bd01c6047808704ee002406389e700161c9434d89ef0ea216c4038408f8dd609dc2cd905e810f00244f2408380124e0a03fc739012606fc091407986ea0f4c0f040778016031a03acbd7000a2cea02ecb090cd6306a029c00b017500ee300803a805f0a5c1e392e70add008e06791888027073c017911707aa07bc05483d10b56008c1e681eb021a042c009874f01b234e426a845f0e7618cc338802d056a00f6077815e805f0f5418481ee80470f540f785ab07aa07bc2fc83d5004600bc88083d502e207bc2fc88d107aa1fc469c83cd024a171ca1283d107aa110446180a9068a0f3401e8673008e001c044402f87aa05c415281ef079a0f440178f470b9212642fb843705e21fc4163802d08bd00be1ea81ef0bf20f54011c1ef07aa02a4009c5ab02f21a42005c00900160dcc1e880050016452c0178013067a03f2005c02f00260014005802306ea19d438f83d100ba0cf407b400b801605e400980050426451c01f813707a20cf404b8119014500e61e8811880370c3c029400b800a01fc1e580090072419400d866500160014009806101961d5c289859b0752279c392869b252601c61e9896c80c32684027c3a913d900e600980050cea0f4c0048005009e004c01c871f00ba029c1b6800502d203ba02ec005008b447c8a3863480730014004804f20ca004c1e8833d007216b46d3804506ea1b4c8a5856b0a4e03bc043898e808b1ce4116823d0c5e1c8c73d84208073001400983d1067a0024027906500720dd48a580fc80731ce4317857f0e4500be00283cb00e1006e009800502d2006c0539065000a00bc1a7866500720dd41e98045229603ba022c739000a06fc862856702f900e6332834f0e720014116862f037e0262017c08f0037184c03c80138072451c00985030072199c030805d07960114783800500ee44cc9108117223e452c041808507a60dd400d801f019a034405f83d10c9e1c840c581e108e23a5c0e0896d29e60ea4017405d800a0172030c005037e013600e808280730f4c3368667000a01840b1804f0e7219b403a83cb20ca001402280390aca0f4401f80ef00b6052201cc0130a063c1c3368075084a00e4002804d01de2ce43308b3c80c31ce433680750796199c83280050b4e018203ac3cb0026140c832811700ea0024022820f0bee021e0f7820e80eb199c6d69064807341943338dad0aaa19b43338739000a00e41e5806180c20114026804f01de029a026c66d000a0132030c34f02ba398c3e940458df642ac186813e8073001433380130a06045c004804f0aaa19b4832859b00723da4a4d87ef025a27a48c889e68073001433380130a06045c004804f20ca07bc2d680db2a0a22e437d90ab0bba021a01bc0371bb60a0c7c4403784fe0282009d0650cda199c39c8013000a0d3c03a857f0b0e0962009c013000a0ea401f4013800a199c02790650026524c2fa86ff0cda166c08b803f13ce279407780370b5a277c2e985ef08624e544f140378df242ac0ed866d20ca1ce484f80610f31004e83286671b5a045c01b80090392001402780450fde00e42d3866d0025011601c85d320ca199c00481c9000a013c910914b0106021489981070796006c00f80cf017e0f4c78383d10c9e0a0425b82c3033a00bc1d4896c8073045c83280370cce00240e48005009e19b401c92212296020c04291332122041c1e5801b003e033c06880bf07a60dd478383d10c9e5274161872100d612cc0ce94f3005e01147ed84031e9100e608b9065006e199c6d6800903920014027866d0fde00e40bc801393be279c218801280730f4c0f78038810f0c348ca40458e562a1455f8815152a0114560404d87a2237a01bc009006e41942cd8005009a16b41e985d3079601fc06583a913be27944b685d113c501368328005223e199c004804f0cda1ce41e9856507a2013404f805b010d00de33686670e7200140bc85cb223e00dc1e8804f11be027c01f4013a0ca199c08b80050012013c6d68013201615d422d949b1f0a27a2009d0650cce36b437580050eba402c004804f1f3a) (ReplayFast.packedGroup 6 0xf345c5405d807e02843a88009002a02b460e814101ae1a6c81988a305ea0172056c0150ea20e945ec8af50cd605040788bd6814300fc019408b903236ac0458d8880cf019c0354089807e031a035d3430a4d01a66d2837f1bcd011e02380691bce02247fe40698106022c6f640479fea37940478fee808b0014004800b07960fcc848914b2442447c08383750c9e01ac38f8045013e00540ad82f2805f011c876878c802716ac44985ab00d21fd422085ab0002004c2fe84cf07a200bc3e580a1015a037c3aa8139079a0e2c09880d904260b8c28480030196165c394828681b30e2c1e880f9088216ac00080130bfa133c01787cb014202b43a7847701be140c38b873b030e453c178831f0eaa000c2cb8729119a016a050c02b00e2534c07a856c80d30f442d58001002600bc2fe83cd09a603640628477294e05d401580ab086a01a40d480f90c16199433880a1061603f206cc5ab0cda1fd40d440c5800217f4a5380ac818701fc1d140bd809e01fc72240478f1a011c07540bba0da15b205bc0b7001d02e628c80371ffe401c04b9008816f2fcc1d28770815b04e403c4069805601c42b68069267d02ae015856e815313cc3c6409b88f204da04bc47f026d022e23e8136810711ec09b408188b604da03fc5a1026d01ee2d1813680f316bc2f440778b5e0642039c5af032901c62e0808280df12ac041406d8b76020a034c5c50105019e2eb808280cb0c5c1fc406180860bb202dc0090235006620a801880b30e9404e40558e4a0312027c513026d012e09b894b016a2a4c9018518808719cc03b40418ba6020a01bc07100f100ae2a18082803f2f540028b388037167c09b40198ad223c2006c6bd06d235b2000d065026e00ac2fb80370002003410790650b52495c00f80311b5a00340008019015a1994329824301f9003600080370056419409b85a90b8e020c3aa800b0012031c0e48671052619cc056804100cd000600580c7008641948a391570036166c00c85c701061d5433886730d4a0004098838d00cd000600590650032006c35280370bee16ac2e38083000206dc0b7800d00cd000600181370096000434287bb043a3a6a025c12700c9010e832801b026e16a42d5859b0032002c06386710cd619cc4db89af136226f44dc891f00c100de832801b0b56010c224401b8056006402580cf006e006c90884db003600dc02580190b8e1ce400580b707d20f5a01bc0370037012c00d90650bee00ac09b85a909ae137c83c9157041d00de39c90650b52012c06785ab00563c442e6800b079e016402a81b5035a00dc227949700d20cb418c8122806f012c06790650b5600ac78885cd0032483c2d4801b0b8e00dc03480bd0ce201fa01bc73903921994027805b0ce200dc07e405b822a154202cd0650bee002c1e7804b019e16ac0158f110b8e1ce426d845708261b64108805901520202025d0650b5600ac78885f70b9a173c2e387390016039402580a521860f3c26d8457082601640db80811bf242742df405991e2044c3058120809741942d5802b1e22173c2e680e50bee16a400c85c7008601dc056866b0ce60164005814b026e020c39c805b084a47840c78003040a002402780ab00960154080844f01d20a7a032c00301061d5481882af2a25016e005814b0e7201b400481c917ca013c3f74059a2ae01ec80d84de808719c403b40418b361fbc04b811a806b0e944f3402b8bea419200cc01920c900860398136803300648a385f50b5200846d38665003216a40108da70b9a002c237866b04cd00862fb801905de00642e385a90e7216ac04d81370016008401380c70532083a013c44900b6478406140218016006411980c68033002c01080190666031a00cd065004217342d5801b001600d402080c7005616ac00c844b0b5211bc0058027029a2d7409b83350a5601b41ea8ed2808339d43df8671068500d600d85cf01c9008639c80bb05e2172c01a85c70b9e008201ac07701760a6c2e390650172042406c84df20ca171c14d80bb017203642e5867102120414339806f0b56166c09b82c90b8e020c00583cd07aa170c056814b0cd6070401a829500ce1cac2ad8855109e220441a88630926123c2da87b900ca0cec021805905e61ce41ec81c3024607244b6808b07be0102033c5ab00cd0366084807b0b560364338844881b30334067867103da09e422b40b98b9641942d585c7017102ee83285ab0b9601dc2e3915701731ce4004866b009e0a7a056c66b1b4d02ae3aa89770a7a02aa028c9b700a226f2040c1b7010242741c591e0815725b44bb897d12fe0d2439b81548153173485581db28be125c1dd80be814f212c09b40a3a1b60522050c2e311f9027e00a808c813b005405c4083807e020c001403f800a005401f40998c3200b400e8711051a0f5a04ac1090bea4182049c485026d023e24181368113122409b4087891604da042c481026d01f6218813680e301c435a86a91a6501e669487851a5501c603e8d2e80cf002c0048c1480c3019c8bd404f813a094a01bc00b0ab2026c01b93d6808f14043b6403b83e20ff41ff8f32807300ec002803917bd00ee00a8b42807300241d28c22806f43342ac855280431734097401587520054023866d002a002401b80470cce30240108a11007653f201bc0150756025200ac0610eba))) (q (ReplayFast.packedGroup 6 0x4e832866b003e002400280e10032004c01f86710ce60086004805b13ce27bc16a89e88033427c0e540139dd60dfc1c08ffd00ca3e92007c00f002601f4050400f8072003c009869b0fd611ac00c401b8036007602e80ac802730841d28bdc801f00c4613400590ce419495c800f003a19ac23a867120ca42ec3a3800503d2047c1e78029241e001c00a40058cd611d4007801d20ca42ec002817104ea19c40f584370216041414f80270041003e00e866b0ce219cc832803f005a07bc0b890bb0e8e087c03c80c9001e042c08280ab002609d411f829e805b0074832802d0e8e01e40d880aa805b419495c401d8ce6418a00ccc29074a2f8a002c0191c5619c401e800500310056019802d010e025c6f340059c56001400e867121ee0052019cdeb1ff6023c802401587e6009400a8087012e027c6f3401587e60054046802d9bda02147fe4019800a007401090f7222619c414a802d03460fcc00c8867009500b60108025052a19cc14e80450dbe00b401987bd202e40347cf863b18720e945f840338dbe025c7eb900f0dda22fc00d807b0dc23da40598031874a2f82016c6df0136024c01b901c800b003c0028673009900a6025801980323ff4802809b1fe9006600c8ffb01063fca00cc093012e3fba007c0050212009400785fd008a002e02d8003009e04d2002c019000a002c15e801d005200b40ac905d019e419447e4019800a002c15e801d005200b40ac801901a200c482e8471001e19b434780470df2008422e81108017002c00c803120ba03340678029003a00cc021866d27d21c0428e844d112500ce019905d01a2033c37190ab000a0074005909f0796033401683cf028e01e405540338016427c00283cb01a2033485d93c300021e3405583cf01f1002e00283cb0066002a023c02d005200740ac82628017002c85d90652785002e8328063000a00c41e680cf20ba01b45d18e2b01a211c402383cb079e42ec3bd80b700fa002a036c01d005200b40ac828e80c70014338803d8796031a00cc00501a200c482e8471021e008400c8e2b0ce219b41e6833c803300141e78005079600b400e874f0e320aca002c00901a200c482e8471001e007404486710ce6006484f8005089a018c01080c50a4d0016066800f011219c43398019213e0014068881d007a03e43c680aa807b022433886730032427c06680cf20ba00b4014801d007a1ce401783d501b100f606680890ce219cc00c909f26e50066068803120ba11c47158021003202bc05e401981a200c482e84710042040c06680cf07e2011c002800f005a00740c6814f011641940de400f80620344007886708dd003e01e8019021a041401080b11c5619b4319800f001200fc082810d0216033c13980ef004a268402781ba807b006483280d1019e04340828021016238ac33686e70c660074014802d0aa24d5c00780ff021600c40f484db007a024401f8098807b00c4014801d00da00fc01e873f060100f6139803c8163419406880cd213e00fc05881e901ad02c684f9065017100660868105004203fc0858031005a00a400e873b0cca38ac00c803f0ade138407d80b080330064069400f821a041406880cd019e00c40168029003a030c84f846f0cd600843388673089a003c39c8001001207bc1ea83cf005e0366421802b02b201bc3c5400f81a2030c84f8005019a003c06bc07901f202aa05cc0d12571003e07f810b005a00a401880c301a2427c2378105021a19ac01086710ce642ec06b8129278624ec2128005019e0f3c3a787170d1624b4640800f0171035e335810502161f7410040c3821a041406880310ce238aca8b8020815f19c47158031003a00043a7873b0e7a1cfc9ff83cf07e6012c02380af0bfa07a483340af803a1d3c39f8001079e0fcc3388e2b00621cec9ff873d0096011c0618673015e06ca061c0d120cd02be33580bd0a4200c405783cf0e7a19ac33890bb000238ac00e83f30096419c02340bd806219ac057867109e638acaa9852f019e042485d83cf07e2011c3a787390e7a012a05dc52f0d6e145a005c00b12e9018e01580bb0155009601f80c70ce600fc00180c70012016c01280350cd60e944f4806320ca13c44f74063807e031c004866b00060e944f4805b004a00d4031909f13c2020434d87290b3616ac09a8da71b0a079a031c03f000600244ef807d00c61fac4f788830002419443a93710269009601f8024806b002401a40b3828a207c612407f858a137a01bc03700fa22fa03ac11303061d34059401fa13e4f0420d400b803e002406b8151001601d403f83e5007e2ec203ac1510eba078c39483a500fe030c6a78a93002a2c243398c1d0d3e0f345b1400b815a002c06b815103c6002400f801500ea04ec584407582a201fc06c804f0be621c442f8015001619c43358a3100921a6c05e87050e1615e40408c1b074a01d206cc04300164ef45ec40d7800202b406c80d7002a00fc57a40d98cba035e00f8009000a19c4339866b00bb01741d28bd917ae2f5404091e50c020b4a02ecc1d183608e460c401f802a007c02e80091611017600f805d0ce203ca00fc05d074a00fc00f867115e9017602e81510143002401f8f6917a101760f1805d007e02b402180a100b502b601f800917b5028634d872520ca013c2cd8e4507f61d543ab804118b6) (q (ReplayFast.packedGroup 5 0x60448673007e000484f80070eba002c3d48024800f001c01f800f213e4e1400140078042010c000801b0eaa001c0098005007e0124021859b079e00541e68205119a225c193886f136a47744b440078002008402180170036000401087390086007400c8089000a00fc29395530046009c279802f07e2210c35b92cd0a5e15fc029810301820a7c1098203254e007c01483d50022001a014c755002a01dc372805512f9007e0a583d500ad006e0108001000a01042d6400f8042010c000803f001e000401080430046554c00c85751b4e007404090630152017c01d83f1005200ac00f801a805300042ba85ad0009009e0218094804301644f7401d8032064c04e401b8002022402180232aa61ce400c802b09e6006c060884301760f34051401b8086149c0378066803319ac0444017807e003e0058024801b1a6c0534007879e1ce401f955309e64b34297806b019e029405f806100de02a4039909f01a9000601f813d000e00142d58001007e031c00780170ce219cc959815717ca003401a400f807e031c33886730035001e00285ab1ed2000401f80890cd6006400793c10ce201d4715844907aa51f400385fb004a3c4401380210039009e975845504ad0076000803f002e00740428dbd06d2365a00ecea906d23dc2003c0890cd600142d5800f0ce211241ea803f0ce61d342128001002e01441e780070196525c227943d02de5154406881310fe236c8d08a6113ce298c40b8a5c801f022433580051b5a0f5401f8001002e02243388035000a00fc0008019002e022433586710ce6003c28185ab002a00744d389df00fa4cc200ec03f00020e9400b401b800a16ac7b480010b3600fc00d400f800a16ac7b48001007e009408f800f0042005c00e803500fa3fbc0428de48037016c0078017003a00d429a807d06a2064a00cc089000219c400c801b00430f3c0034019800a455c2d5910b0031006e002803f011219c40008017006a19ac2d586731ed2003c00e807d2416001400085f7023e0bca00cc07f08910016044800920ca0014338866b003200fc00d401f81ea0ef4038401b800600d402c869b13de53244f440198ce6005601f805a800b19cc28180050bfa004e01f800a800b002400293d1007e4194339866b0ce2004c7b4800f0036007400292eb01c2038c152816b00b6000c057803504ea1a6c03e88c913de0aa44f44013800a19ac3399065213e007c009800925d6008493f87190ade445c00c80b520c60052010d3d10009006600283cf0549004e33586710ce6419401f80210026009c043866b003e0014832837725d600643d0829500d1009e33990630049) (ReplayFast.packedGroup 1 0x120224338803f000600142cd80070ea200040448673074a279c4ef800d13d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38933 : (runProg 6 (evenMask 217) (s38933,get4 s38933 0) p38933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h111 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7782,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4822 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1614 32),Z5427,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),Z6873,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z190 u100 100),Z3780,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z976,Z4917,Z976,Z976⟩,⟨Z1825,Z5583,Z1825,Z1825⟩,⟨Z2757,Z7067,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4014 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5085,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5782,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7302,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z624,(R (R Z4747 u12 12) u76 76),Z624,Z624⟩,⟨(R u28 Z1349 28),(R Z5255 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2217,Z6585,Z2217,Z2217⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3627,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R Z4853 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6901,Z2579,Z2579⟩⟩,⟨⟨Z272,Z3826,Z272,Z272⟩,⟨Z1023,Z4978,Z1023,Z1023⟩,⟨Z1897,(R Z5671 u100 100),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z7112,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4166,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1191 32),(R Z5131 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2071,Z5846,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7405,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4765 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1392 u92 92),Z5295,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2247,Z6755,Z2247,Z2247⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z912,(R (R Z4871 u12 12) u76 76),Z912,Z912⟩,⟨Z1755,(R Z5521 u100 100),Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z6938,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3873,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5016,Z1072,Z1072⟩,⟨Z1931,(R Z5693 u100 100),Z1931,Z1931⟩,⟨Z2851,Z7193,Z2851,Z2851⟩⟩,⟨⟨Z476,Z4292,Z476,Z476⟩,⟨(R Z1232 u96 96),Z5157,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2112 121),Z6047,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),Z7457,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4784 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5354 u100 100),Z1484,Z1484⟩,⟨(R (R Z2346 u110 110) u125 125),Z6799,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,Z7668,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R (R Z4891 u12 12) u76 76),Z947,Z947⟩,⟨Z1787,Z5550,Z1787,Z1787⟩,⟨Z2659,Z7010,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3975 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1104 94),Z5055,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨Z2873,Z7265,Z2873,Z2873⟩⟩,⟨⟨Z531,(R Z4498 u100 100),Z531,Z531⟩,⟨Z1282,(R Z5210 u100 100),Z1282,Z1282⟩,⟨(R Z2161 u46 46),Z6351,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4804 u12 12) u76 76),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1560 32),Z5387,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2449 111),Z6834,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7793,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5449 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),Z4931,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1833,(R Z5656 u100 100),Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u125 125),Z7071,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4024 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5092,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,Z5793,Z2035,Z2035⟩,⟨(R u57 Z2942 57),Z7347,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z638,(R (R Z4752 u12 12) u76 76),Z638,Z638⟩,⟨Z1359,Z5265,Z1359,Z1359⟩,⟨Z2223,Z6715,Z2223,Z2223⟩,⟨Z3357,Z7580,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R (R Z4858 u12 12) u76 76),Z894,Z894⟩,⟨Z1717,Z5480,Z1717,Z1717⟩,⟨Z2585,Z6919,Z2585,Z2585⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1041,(R Z4994 u100 100),Z1041,Z1041⟩,⟨Z1903,(R Z5676 u100 100),Z1903,Z1903⟩,⟨Z2826,Z7138,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4174,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),(R Z5135 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2078 u100 100),Z5853,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7417,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4770 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5303,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u124 Z2274 124),Z6759,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3415,Z7619,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z916,(R (R Z4876 u12 12) u76 76),Z916,Z916⟩,⟨(R Z1759 u100 100),(R Z5527 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2644 116),Z6950,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3877,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5023,Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R Z5698 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2855,Z7218,Z2855,Z2855⟩⟩,⟨⟨(R Z488 u76 76),(R Z4376 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),Z5175,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6115,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z7463,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4789 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1499 u125 125),(R Z5358 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2431 111),Z6807,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3458,Z7677,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z4897 u12 12) u76 76),Z958,Z958⟩,⟨Z1791,Z5562,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z7026,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3980 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1113 94),Z5063,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1990 7),Z5747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,Z7273,Z2877,Z2877⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4734 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1302 28),Z5225,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2171,Z6383,Z2171,Z2171⟩,⟨(R u111 Z3256 111),Z7516,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z799,(R (R Z4808 u12 12) u76 76),Z799,Z799⟩,⟨Z1594,Z5402,Z1594,Z1594⟩,⟨(R u111 Z2453 111),Z6850,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3517,Z7722,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7803,(R u1 Z16 1)⟩,⟨Z859,(R (R (R Z4843 u12 12) u76 76) u100 100),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,Z4952,Z1002,Z1002⟩,⟨(R Z1843 u52 52),(R Z5660 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2771 u125 125),Z7076,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4031 u12 12) u76 76),Z386,Z386⟩,⟨(R u71 Z1167 71),Z5105,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2046,Z5804,Z2046,Z2046⟩,⟨(R u57 Z2946 57),Z7371,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,(R (R Z4757 u12 12) u76 76),Z649,Z649⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R (R Z4862 u12 12) u76 76),Z902,Z902⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨Z2596,Z6925,Z2596,Z2596⟩⟩,⟨⟨Z297,Z3837,Z297,Z297⟩,⟨Z1048,(R Z4998 u100 100),Z1048,Z1048⟩,⟨Z1919,(R Z5681 u100 100),Z1919,Z1919⟩,⟨Z2831,Z7147,Z2831,Z2831⟩⟩,⟨⟨Z440,(R Z4208 u100 100),Z440,Z440⟩,⟨Z1212,Z5145,Z1212,Z1212⟩,⟨(R Z2082 u100 100),Z5859,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3031 57),Z7435,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4775 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨Z2313,Z6785,Z2313,Z2313⟩,⟨Z3425,Z7639,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z4880 u12 12) u76 76),Z935,Z935⟩,⟨Z1763,Z5532,Z1763,Z1763⟩,⟨(R u116 Z2648 116),Z6976,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5042,Z1082,Z1082⟩,⟨Z1954,(R Z5704 u100 100),Z1954,Z1954⟩,⟨Z2862,Z7223,Z2862,Z2862⟩⟩,⟨⟨(R Z492 u76 76),(R Z4472 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1268 121),Z5191,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6295,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7475,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4793 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5373,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 Z2438 111),Z6812,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3471,Z7700,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z967,Z4904,Z967,Z967⟩,⟨(R Z1814 u100 100),Z5568,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7054,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3990 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),Z5070,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7293,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z602,(R (R (R Z4739 u12 12) u76 76) u100 100),Z602,Z602⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨(R (R Z2187 u110 110) u122 122),Z6469,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3318,Z7532,Z3318,Z3318⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1600 u96 96),Z5409,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6856,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3524,Z7770,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7823,(R u65 Z20 65)⟩,⟨Z877,(R (R (R Z4848 u12 12) u76 76) u100 100),Z877,Z877⟩,⟨(R u65 Z1698 65),Z5467,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z3821,Z267,Z267⟩,⟨(R u116 Z1009 116),Z4963,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1885,(R Z5666 u100 100),Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z7084,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4076 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5127 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z5840,Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z7384,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R (R Z4761 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1388 u92 92),Z5286,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,Z6740,Z2239,Z2239⟩,⟨Z3382,Z7605,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R (R Z4867 u12 12) u76 76),Z906,Z906⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨Z2630,Z6933,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z305 7),Z3854,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,Z5009,Z1058,Z1058⟩,⟨Z1923,(R Z5687 u100 100),Z1923,Z1923⟩,⟨Z2842,Z7158,Z2842,Z2842⟩⟩,⟨⟨(R Z464 u12 12),(R Z4267 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1227,Z5151,Z1227,Z1227⟩,⟨(R u57 Z2091 57),Z6005,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7453,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z705,(R (R Z4779 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1472 u30 30),Z5334,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2320 u46 46),Z6793,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,Z7659,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,(R (R Z4886 u12 12) u76 76),Z942,Z942⟩,⟨Z1771,Z5541,Z1771,Z1771⟩,⟨Z2655,Z6988,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1098 u30 30),Z5047,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u118 118),Z5713,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2866,Z7258,Z2866,Z2866⟩⟩,⟨⟨(R Z515 u12 12),(R Z4489 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6325,Z2151,Z2151⟩,⟨(R u62 Z3181 62),Z7495,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4798 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u111 Z2443 111),Z6824,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3491,Z7706,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z971,Z4910,Z971,Z971⟩,⟨Z1819,Z5576,Z1819,Z1819⟩,⟨Z2735,Z7060,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5080,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5776,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u116 Z2910 116),Z7298,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z618,(R (R Z4743 u12 12) u76 76),Z618,Z618⟩,⟨(R u28 Z1342 28),(R Z5250 u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2210 u47 47),Z6569,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3325,Z7539,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4818 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u96 96),Z5421,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u111 Z2489 111),Z6863,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3534,Z7776,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7783,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4823 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5444 u100 100),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2512 57),Z6874,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3782,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R Z4925 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1827,(R Z5653 u100 100),Z1827,Z1827⟩,⟨Z2758,Z7068,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4017 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5087,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z7314,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z625,(R (R Z4748 u12 12) u76 76),Z625,Z625⟩,⟨(R u28 Z1350 28),Z5258,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2219,Z6609,Z2219,Z2219⟩,⟨Z3352,Z7556,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z888,(R (R Z4854 u12 12) u76 76),Z888,Z888⟩,⟨Z1706,Z5476,Z1706,Z1706⟩,⟨(R Z2581 u52 52),Z6904,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨Z1025,(R Z4991 u100 100),Z1025,Z1025⟩,⟨Z1898,(R Z5672 u100 100),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z7113,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4168,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),(R Z5132 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2072,Z5847,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7412,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4767 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1393,Z5299,Z1393,Z1393⟩,⟨Z2253,Z6756,Z2253,Z2253⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z913,(R (R Z4872 u12 12) u76 76),Z913,Z913⟩,⟨Z1756,(R Z5522 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2640 116),Z6939,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3874,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,Z5018,Z1073,Z1073⟩,⟨Z1937,(R Z5694 u100 100),Z1937,Z1937⟩,⟨Z2852,Z7195,Z2852,Z2852⟩⟩,⟨⟨Z484,Z4294,Z484,Z484⟩,⟨(R Z1233 u96 96),Z5160,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2115 121),Z6067,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),Z7460,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4785 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z5355 u100 100),Z1485,Z1485⟩,⟨(R u111 Z2428 111),Z6800,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3452,Z7672,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,(R (R Z4893 u12 12) u76 76),Z948,Z948⟩,⟨Z1788,Z5553,Z1788,Z1788⟩,⟨Z2665,Z7016,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3976 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1107 94),Z5057,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,Z7266,Z2874,Z2874⟩⟩,⟨⟨Z535,(R Z4500 u100 100),Z535,Z535⟩,⟨Z1288,Z5212,Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6359,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7513,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4805 u12 12) u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1566,Z5389,Z1566,Z1566⟩,⟨(R u111 Z2450 111),Z6835,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3503,Z7714,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7798,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R Z5451 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3787,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),Z4934,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1836,(R Z5657 u100 100),Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),Z7073,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4026 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5099,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5799,Z2041,Z2041⟩,⟨(R u57 Z2943 57),Z7362,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z644,(R (R Z4753 u12 12) u76 76),Z644,Z644⟩,⟨Z1378,Z5268,Z1378,Z1378⟩,⟨Z2224,Z6716,Z2224,Z2224⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z4859 u12 12) u76 76),Z897,Z897⟩,⟨Z1720,Z5488,Z1720,Z1720⟩,⟨(R Z2586 u52 52),Z6920,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z294,Z3831,Z294,Z294⟩,⟨Z1044,(R Z4995 u100 100),Z1044,Z1044⟩,⟨Z1905,(R Z5677 u100 100),Z1905,Z1905⟩,⟨Z2827,Z7139,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z430 65),Z4176,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1202 32),(R Z5137 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2079 u100 100),Z5854,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,Z7423,Z3018,Z3018⟩⟩,⟨⟨(R u94 Z684 94),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5304,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u124 Z2280 124),Z6764,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3418,Z7622,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4877 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1760 u100 100),(R Z5528 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2645 116),Z6953,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5026,Z1077,Z1077⟩,⟨(R Z1949 u46 46),(R Z5699 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2856,Z7219,Z2856,Z2856⟩⟩,⟨⟨(R Z489 u76 76),Z4408,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1242 57),Z5183,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6179,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7468,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4790 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5360 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u111 Z2433 111),Z6809,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3467,Z7697,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z4898 u12 12) u76 76),Z961,Z961⟩,⟨Z1802,Z5563,Z1802,Z1802⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7037,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3984 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z7274,Z2878,Z2878⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4735 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1313 u30 30),Z5227,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2177,Z6425,Z2177,Z2177⟩,⟨(R u111 Z3257 111),Z7517,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4809 u12 12) u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1595,Z5403,Z1595,Z1595⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3519,Z7723,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,Z7808,(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z4844 u12 12) u76 76) u100 100),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5461,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 Z1003 116),(R Z4954 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1844 u52 52),(R Z5663 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2774 62),Z7077,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z387,(R (R Z4036 u12 12) u76 76),Z387,Z387⟩,⟨(R u71 Z1169 71),Z5108,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7377,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,(R (R Z4758 u12 12) u76 76),Z650,Z650⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨(R u111 Z2232 111),Z6732,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3376,Z7599,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z903,(R (R Z4863 u12 12) u76 76),Z903,Z903⟩,⟨Z1729,Z5495,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z6926,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z298,Z3839,Z298,Z298⟩,⟨Z1049,(R Z4999 u100 100),Z1049,Z1049⟩,⟨Z1920,(R Z5682 u100 100),Z1920,Z1920⟩,⟨Z2832,Z7152,Z2832,Z2832⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨Z1220,Z5148,Z1220,Z1220⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7437,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4776 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1464,Z5326,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u47 47),Z6786,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3427,Z7652,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,(R (R Z4883 u12 12) u76 76),Z938,Z938⟩,⟨(R Z1764 u100 100),Z5534,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2649 116),Z6978,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3882,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1083,Z5043,Z1083,Z1083⟩,⟨Z1957,(R Z5706 u100 100),Z1957,Z1957⟩,⟨Z2863,Z7232,Z2863,Z2863⟩⟩,⟨⟨Z493,(R Z4473 u100 100),Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5196 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,Z6313,Z2131,Z2131⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7478,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4794 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5375,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u111 Z2439 111),Z6813,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z968,Z4906,Z968,Z968⟩,⟨(R Z1815 u100 100),Z5571,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7055,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3992 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5076 u100 100),Z1129,Z1129⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5771,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2902 u64 64),Z7294,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4740 u12 12) u76 76),Z609,Z609⟩,⟨(R u94 Z1331 94),(R Z5247 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6471,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4815 u12 12) u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1601 u96 96),Z5414,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6857,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3525,Z7771,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7826,(R u65 Z21 65)⟩,⟨Z879,(R (R Z4849 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1700 65),Z5468,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6896,Z2556,Z2556⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R u116 Z1012 116),Z4965,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1893,(R Z5667 u100 100),Z1893,Z1893⟩,⟨(R u62 Z2783 62),Z7087,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4128,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R Z5128 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5842,Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z7387,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R (R Z4762 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1389 u92 92),Z5289,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6741,Z2242,Z2242⟩,⟨Z3384,Z7606,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z4868 u12 12) u76 76),Z909,Z909⟩,⟨Z1743,Z5502,Z1743,Z1743⟩,⟨Z2632,Z6934,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1062,Z5012,Z1062,Z1062⟩,⟨Z1924,(R Z5688 u100 100),Z1924,Z1924⟩,⟨Z2848,Z7162,Z2848,Z2848⟩⟩,⟨⟨(R Z466 u12 12),Z4274,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1229 u96 96),Z5152,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2093 57),Z6007,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7454,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4780 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z5337,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2332 111),Z6795,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3443,Z7661,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R (R Z4888 u12 12) u76 76),Z943,Z943⟩,⟨Z1773,Z5542,Z1773,Z1773⟩,⟨Z2656,Z7001,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1100 u30 30),Z5048,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5732,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2868,Z7259,Z2868,Z2868⟩⟩,⟨⟨(R Z517 u12 12),(R Z4490 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),Z5203,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),Z6327,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7496,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4799 u12 12) u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u32 Z1554 32),Z5381,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2444 111),Z6831,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3495,Z7707,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z179,Z3775,Z179,Z179⟩,⟨(R u28 Z972 28),Z4911,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1820,Z5577,Z1820,Z1820⟩,⟨Z2740,Z7061,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z5081,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5778,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),Z7299,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z620,(R (R Z4744 u12 12) u76 76),Z620,Z620⟩,⟨(R u28 Z1343 28),(R Z5251 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2212 u47 47),Z6577,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3326,Z7540,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4819 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1605,Z5422,Z1605,Z1605⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,⟨Z3545,Z7777,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7787,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z4825 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5446 u100 100),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3783,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z981 28),Z4926,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1829,(R Z5654 u100 100),Z1829,Z1829⟩,⟨Z2761,Z7069,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4019 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5088,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2032,Z5785,Z2032,Z2032⟩,⟨(R u57 Z2938 57),Z7326,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z632,(R (R Z4750 u12 12) u76 76),Z632,Z632⟩,⟨Z1352,Z5262,Z1352,Z1352⟩,⟨(R u111 Z2220 111),Z6635,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3353,Z7572,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z891,(R (R Z4855 u12 12) u76 76),Z891,Z891⟩,⟨Z1712,Z5477,Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z6911,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,⟨Z1028,(R Z4992 u100 100),Z1028,Z1028⟩,⟨Z1900,(R Z5674 u100 100),Z1900,Z1900⟩,⟨(R u62 Z2792 62),Z7122,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1195,(R Z5133 u100 100),Z1195,Z1195⟩,⟨Z2076,Z5849,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7414,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4768 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5300,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2269,Z6757,Z2269,Z2269⟩,⟨Z3412,Z7614,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z914,(R (R Z4873 u12 12) u76 76),Z914,Z914⟩,⟨Z1757,(R Z5524 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2642 116),Z6940,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,Z5020,Z1074,Z1074⟩,⟨Z1940,(R Z5695 u100 100),Z1940,Z1940⟩,⟨Z2853,Z7196,Z2853,Z2853⟩⟩,⟨⟨Z486,Z4302,Z486,Z486⟩,⟨(R Z1234 u96 96),Z5171,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2117 121),Z6077,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z7461,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,(R Z5356 u100 100),Z1487,Z1487⟩,⟨(R u111 Z2429 111),Z6801,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3454,Z7673,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R (R Z4894 u12 12) u76 76),Z950,Z950⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7022,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3978 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z5058,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5743,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2875,Z7267,Z2875,Z2875⟩⟩,⟨⟨(R Z540 u76 76),(R Z4502 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1290 28),Z5221,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2164,Z6375,Z2164,Z2164⟩,⟨(R u111 Z3254 111),Z7514,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4806 u12 12) u76 76),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1579,Z5397,Z1579,Z1579⟩,⟨(R u111 Z2451 111),Z6848,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,Z7799,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5453 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,(R Z4940 u100 100),Z997,Z997⟩,⟨(R Z1839 u52 52),(R Z5658 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7074,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4028 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5101,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z5801,Z2042,Z2042⟩,⟨(R u57 Z2944 57),Z7364,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z646,(R (R Z4754 u12 12) u76 76),Z646,Z646⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2225,Z6723,Z2225,Z2225⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z4860 u12 12) u76 76),Z899,Z899⟩,⟨Z1723,Z5490,Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6923,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨Z1046,(R Z4996 u100 100),Z1046,Z1046⟩,⟨Z1911,(R Z5679 u100 100),Z1911,Z1911⟩,⟨Z2828,Z7145,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4178,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,Z5138,Z1205,Z1205⟩,⟨Z2080,Z5856,Z2080,Z2080⟩,⟨(R u57 Z3029 57),Z7425,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4773 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5307,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6773,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3422,Z7634,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4878 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1761 u100 100),(R Z5529 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2646 116),Z6955,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R Z1950 u46 46),(R Z5701 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2859,Z7220,Z2859,Z2859⟩⟩,⟨⟨(R Z490 u76 76),(R Z4469 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1248 57),Z5184,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6269,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7469,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4791 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5362 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u111 Z2435 111),Z6810,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3469,Z7698,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,(R (R Z4900 u12 12) u76 76),Z964,Z964⟩,⟨Z1805,Z5565,Z1805,Z1805⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7047,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3986 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1116 94),Z5066,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z7278,Z2888,Z2888⟩⟩,⟨⟨Z545,(R (R Z4736 u12 12) u76 76),Z545,Z545⟩,⟨(R u94 Z1319 94),Z5229,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6427,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7518,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4810 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1597,Z5405,Z1597,Z1597⟩,⟨Z2472,Z6852,Z2472,Z2472⟩,⟨Z3521,Z7726,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,Z7811,(R u1 Z18 1)⟩,⟨Z873,(R (R (R Z4845 u12 12) u76 76) u100 100),Z873,Z873⟩,⟨(R u65 Z1694 65),Z5464,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1006 116),Z4956,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1871,(R Z5664 u100 100),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z7078,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4038 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5112,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z5825,Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7382,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,(R (R Z4759 u12 12) u76 76),Z651,Z651⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨(R u111 Z2233 111),Z6733,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3378,Z7601,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z904,(R (R Z4864 u12 12) u76 76),Z904,Z904⟩,⟨Z1731,Z5496,Z1731,Z1731⟩,⟨(R (R Z2611 u118 118) u122 122),Z6927,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3840,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1053,Z5005,Z1053,Z1053⟩,⟨Z1921,(R Z5683 u100 100),Z1921,Z1921⟩,⟨Z2836,Z7153,Z2836,Z2836⟩⟩,⟨⟨(R Z461 u12 12),Z4258,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1221,Z5149,Z1221,Z1221⟩,⟨(R u57 Z2086 57),Z5863,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7438,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4777 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1469 u30 30),(R Z5328 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6787,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3428,Z7654,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R (R Z4884 u12 12) u76 76),Z940,Z940⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨Z2651,Z6983,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1086,Z5044,Z1086,Z1086⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨Z2864,Z7239,Z2864,Z2864⟩⟩,⟨⟨Z506,(R Z4475 u100 100),Z506,Z506⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6321,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7482,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4795 u12 12) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5376,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u111 Z2440 111),Z6814,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3488,Z7704,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z164,Z164⟩,⟨Z969,Z4907,Z969,Z969⟩,⟨(R Z1816 u100 100),Z5572,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7056,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3994 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5078,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5774,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7295,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4741 u12 12) u76 76),Z611,Z611⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5248 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2189,Z6509,Z2189,Z2189⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4816 u12 12) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1602 u96 96),Z5416,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u111 Z2485 111),Z6858,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3527,Z7772,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7829,(R u65 Z22 65)⟩,⟨Z882,(R (R Z4850 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1701 65),Z5470,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6897,Z2560,Z2560⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨(R u116 Z1015 116),(R Z4967 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1894,(R Z5668 u100 100),Z1894,Z1894⟩,⟨(R u62 Z2786 62),Z7089,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5129 u100 100),Z1177,Z1177⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R (R Z4763 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1390 u92 92),Z5292,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨Z3385,Z7607,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,(R (R Z4869 u12 12) u76 76),Z910,Z910⟩,⟨Z1744,Z5505,Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z6935,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,Z5013,Z1067,Z1067⟩,⟨Z1925,(R Z5689 u100 100),Z1925,Z1925⟩,⟨Z2849,Z7173,Z2849,Z2849⟩⟩,⟨⟨Z472,Z4278,Z472,Z472⟩,⟨(R Z1230 u96 96),Z5153,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2095 57),Z6029,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7455,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4781 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),(R Z5352 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 Z2334 111),Z6797,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3445,Z7662,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨Z944,(R (R Z4889 u12 12) u76 76),Z944,Z944⟩,⟨Z1777,Z5543,Z1777,Z1777⟩,⟨Z2657,Z7003,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),(R Z3927 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),Z5050,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5738,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2869,Z7261,Z2869,Z2869⟩⟩,⟨⟨(R Z518 u12 12),(R Z4491 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),Z5204,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6329,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,Z7497,Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R (R Z4801 u12 12) u76 76) u100 100),Z758,Z758⟩,⟨(R u32 Z1557 32),Z5384,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2446 111),Z6832,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3776,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z973,Z4913,Z973,Z973⟩,⟨Z1822,Z5580,Z1822,Z1822⟩,⟨Z2741,Z7062,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4010 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5083,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5779,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2914,Z7300,Z2914,Z2914⟩⟩,⟨⟨Z621,(R (R Z4745 u12 12) u76 76),Z621,Z621⟩,⟨(R u28 Z1346 28),(R Z5252 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2214 u47 47),Z6579,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3328,Z7541,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4820 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5425,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6865,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3546,Z7778,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z7790,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5448 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z6885,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨Z2764,Z7070,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4022 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5090 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,Z5787,Z2033,Z2033⟩,⟨(R u57 Z2939 57),Z7337,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z635,(R (R Z4751 u12 12) u76 76),Z635,Z635⟩,⟨Z1358,Z5264,Z1358,Z1358⟩,⟨(R u111 Z2222 111),Z6713,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3355,Z7579,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z892,(R (R Z4856 u12 12) u76 76),Z892,Z892⟩,⟨Z1715,Z5478,Z1715,Z1715⟩,⟨(R Z2584 u52 52),Z6918,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1032,(R Z4993 u100 100),Z1032,Z1032⟩,⟨Z1902,(R Z5675 u100 100),Z1902,Z1902⟩,⟨Z2825,Z7137,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4172,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1197 32),(R Z5134 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2077 u100 100),Z5851,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7416,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4769 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 Z1396 28),Z5302,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u124 Z2271 124),Z6758,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3413,Z7618,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R (R Z4875 u12 12) u76 76),Z915,Z915⟩,⟨Z1758,(R Z5526 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2643 116),Z6941,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3876,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5021,Z1075,Z1075⟩,⟨Z1943,(R Z5697 u100 100),Z1943,Z1943⟩,⟨Z2854,Z7209,Z2854,Z2854⟩⟩,⟨⟨(R Z487 u76 76),Z4358,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1235,Z5172,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6111,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7462,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4788 u12 12) u76 76),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1490,(R Z5357 u100 100),Z1490,Z1490⟩,⟨(R u111 Z2430 111),Z6802,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R (R Z4895 u12 12) u76 76),Z952,Z952⟩,⟨Z1790,Z5560,Z1790,Z1790⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7023,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨Z334,(R (R Z3979 u12 12) u76 76),Z334,Z334⟩,⟨(R u94 Z1110 94),(R Z5061 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1987 7),Z5744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2876,Z7272,Z2876,Z2876⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4733 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1291 28),(R Z5223 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2166,Z6379,Z2166,Z2166⟩,⟨Z3255,Z7515,Z3255,Z3255⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4807 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1592,Z5400,Z1592,Z1592⟩,⟨(R u111 Z2452 111),Z6849,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3506,Z7719,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7802,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1680,Z5454,Z1680,Z1680⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1000 116),Z4949,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1842 u52 52),(R Z5659 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7075,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4030 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5103 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z7366,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R (R (R Z4756 u12 12) u76 76) u100 100),Z647,Z647⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R u111 Z2226 111),Z6725,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R (R Z4861 u12 12) u76 76),Z901,Z901⟩,⟨Z1724,Z5493,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6924,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨Z1047,(R Z4997 u100 100),Z1047,Z1047⟩,⟨Z1914,(R Z5680 u100 100),Z1914,Z1914⟩,⟨Z2830,Z7146,Z2830,Z2830⟩⟩,⟨⟨Z436,Z4186,Z436,Z436⟩,⟨Z1209,Z5142,Z1209,Z1209⟩,⟨(R Z2081 u100 100),Z5857,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3030 57),Z7428,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z689,(R (R Z4774 u12 12) u76 76),Z689,Z689⟩,⟨Z1447,(R Z5315 u100 100),Z1447,Z1447⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R (R Z4879 u12 12) u76 76),Z928,Z928⟩,⟨(R Z1762 u100 100),(R Z5531 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2647 116),Z6965,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1080,Z5033,Z1080,Z1080⟩,⟨Z1951,(R Z5702 u100 100),Z1951,Z1951⟩,⟨Z2860,Z7221,Z2860,Z2860⟩⟩,⟨⟨Z491,(R Z4471 u100 100),Z491,Z491⟩,⟨(R u121 Z1265 121),Z5187,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6271,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7474,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4792 u12 12) u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5370,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u111 Z2437 111),Z6811,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3470,Z7699,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z966,(R (R Z4902 u12 12) u76 76),Z966,Z966⟩,⟨(R Z1813 u100 100),Z5566,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2705 116),Z7053,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3988 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1119 94),Z5068,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7279,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4737 u12 12) u76 76),Z599,Z599⟩,⟨(R u94 Z1320 94),Z5232,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6457,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3317,Z7531,Z3317,Z3317⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4812 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1598,Z5407,Z1598,Z1598⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6855,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3522,Z7769,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,Z7814,(R u65 Z19 65)⟩,⟨Z875,(R (R (R Z4846 u12 12) u76 76) u100 100),Z875,Z875⟩,⟨(R u65 Z1695 65),Z5466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6894,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1008,Z4960,Z1008,Z1008⟩,⟨Z1879,(R Z5665 u100 100),Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z7081,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4046 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5114,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z5839,Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z7383,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,(R (R Z4760 u12 12) u76 76),Z652,Z652⟩,⟨Z1387,Z5285,Z1387,Z1387⟩,⟨(R u111 Z2234 111),Z6739,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3380,Z7604,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,(R (R Z4865 u12 12) u76 76),Z905,Z905⟩,⟨Z1732,Z5498,Z1732,Z1732⟩,⟨Z2613,Z6932,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3841,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z5006,Z1056,Z1056⟩,⟨Z1922,(R Z5684 u100 100),Z1922,Z1922⟩,⟨Z2839,Z7157,Z2839,Z2839⟩⟩,⟨⟨(R Z462 u12 12),(R Z4265 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1224,Z5150,Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z5993,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4778 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1470 u30 30),Z5332,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6788,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3430,Z7656,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z4885 u12 12) u76 76),Z941,Z941⟩,⟨Z1768,Z5539,Z1768,Z1768⟩,⟨Z2652,Z6986,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨(R (R Z1971 u110 110) u118 118),Z5712,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2865,Z7242,Z2865,Z2865⟩⟩,⟨⟨(R Z514 u12 12),(R Z4484 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z5199,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z6323,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7490,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4796 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5377,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u111 Z2441 111),Z6823,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z970,(R Z4909 u100 100),Z970,Z970⟩,⟨Z1817,Z5574,Z1817,Z1817⟩,⟨Z2719,Z7059,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3996 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5079,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5775,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7296,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4742 u12 12) u76 76),Z615,Z615⟩,⟨Z1341,(R Z5249 u100 100),Z1341,Z1341⟩,⟨Z2198,Z6511,Z2198,Z2198⟩,⟨Z3322,Z7538,Z3322,Z3322⟩⟩,⟨⟨Z811,(R (R Z4817 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1603 u96 96),(R Z5419 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u111 Z2487 111),Z6859,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3531,Z7775,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R (R Z4852 u12 12) u76 76),Z884,Z884⟩,⟨(R u65 Z1703 65),Z5472,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6900,Z2570,Z2570⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R Z1017 u92 92),Z4976,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1895,(R Z5669 u100 100),Z1895,Z1895⟩,⟨(R u62 Z2787 62),Z7101,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5130 u100 100),Z1182,Z1182⟩,⟨Z2070,Z5844,Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z7404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R (R Z4764 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1391 u92 92),Z5293,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2244,Z6743,Z2244,Z2244⟩,⟨Z3386,Z7608,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z911,(R (R Z4870 u12 12) u76 76),Z911,Z911⟩,⟨Z1746,Z5507,Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z6937,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z311 7),Z3868,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1070,Z5015,Z1070,Z1070⟩,⟨Z1928,(R Z5690 u100 100),Z1928,Z1928⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨Z473,Z4290,Z473,Z473⟩,⟨Z1231,Z5154,Z1231,Z1231⟩,⟨(R u57 Z2100 57),Z6031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7456,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4783 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1478 94),(R Z5353 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 Z2336 111),Z6798,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3446,Z7667,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R (R Z4890 u12 12) u76 76),Z945,Z945⟩,⟨Z1782,Z5545,Z1782,Z1782⟩,⟨Z2658,Z7005,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3973 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5051,Z1103,Z1103⟩,⟨(R (R Z1976 u110 110) u118 118),Z5739,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2872,Z7264,Z2872,Z2872⟩⟩,⟨⟨Z519,(R Z4494 u100 100),Z519,Z519⟩,⟨(R u121 Z1280 121),Z5208,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2160,Z6333,Z2160,Z2160⟩,⟨(R (R Z3232 u47 47) u64 64),Z7506,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4803 u12 12) u76 76),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1558 32),Z5385,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2448 111),Z6833,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3500,Z7712,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3778,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z975 28),Z4915,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1823,Z5581,Z1823,Z1823⟩,⟨Z2744,Z7063,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4012 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5084,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z5780,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),Z7301,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z623,(R (R Z4746 u12 12) u76 76),Z623,Z623⟩,⟨(R u28 Z1347 28),(R Z5254 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 Z2216 111),Z6581,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3335,Z7546,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4821 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5426,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2507,Z6869,Z2507,Z2507⟩,⟨Z3550,Z7781,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38933 ok38933)
