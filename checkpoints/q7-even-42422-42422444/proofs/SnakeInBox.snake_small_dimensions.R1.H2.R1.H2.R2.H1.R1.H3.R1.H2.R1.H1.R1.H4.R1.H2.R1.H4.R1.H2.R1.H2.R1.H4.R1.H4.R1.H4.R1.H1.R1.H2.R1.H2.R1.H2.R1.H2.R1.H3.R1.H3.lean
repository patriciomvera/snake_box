import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s40071 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 7674566195271317061658) (lf 90117)) (node (lf 53328528777233) (lf 92369177640984) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 123151745351724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 936830094608564244) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 11274518539) (lf 8560181070686570725444) (lf 684626317392527492)) (node (lf 128104984289445) (lf 981868287690981400) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085556881) (lf 9371900852629469298742) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 8560054936911655288840) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 136347495268363) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 981901273039798300) (lf 16174686353) (lf 16174686353)) (node (lf 123159866671256) (lf 1144042956669141050) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227927) (lf 6494001588452941152268) (lf 3227927) (lf 3227927))) (node (node (lf 5972893719) (lf 1008922874092453972) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 128654135607368) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603460) (lf 1026937269984608340) (lf 127558718603460) (lf 127558718603460)) (node (lf 3211591) (lf 7674584206371291693076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597573) (lf 3375485) (lf 7969786158045244817434) (lf 1597573)) (node (lf 2885984291) (lf 83567715909656) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 139646433148972) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 5534689829625983565832) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217674757) (lf 125351036682251) (lf 42334217674757) (lf 42334217674757)) (node (lf 90068884532267569981440010) (lf 9372026936926361485336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 8855446061760190873654) (lf 14698569875) (lf 14698569875)) (node (lf 136905708339416) (lf 5682263784414951669772) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 1144037459110920220) (lf 3691307031) (lf 3691307031)) (node (lf 17114603739) (lf 1053958868151468104) (lf 17114603739) (lf 17114603739)) (node (lf 3293473) (lf 7305793435686459179020) (lf 3293473) (lf 3293473))) (node (node (lf 119307817394325) (lf 136348502523990) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289283) (lf 1080980470076670036) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847495) (lf 9150639019429028773972) (lf 16577847495) (lf 16577847495)) (node (lf 3342673) (lf 8781541973183208931348) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 83572212072472) (lf 7969759141945038684196) (lf 1409392645)) (node (lf 6778298373) (lf 8633895965198249279512) (lf 6778298373) (lf 6778298373)) (node (lf 114362968211596) (lf 981884780365168694) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792259289136) (lf 7231799291609604079624) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647199) (lf 116559507972180) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 116553870049308) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 119852807815226) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783935) (lf 6272568601973985820684) (lf 17114783935) (lf 17114783935))) (node (node (lf 954846693886673028) (lf 125353654517818) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 125355600674860) (lf 991257) (lf 991257)) (node (lf 1585320401054597152) (lf 1026943867054456904) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 7010438369321756573716) (lf 3457325) (lf 3457325))) (node (node (lf 86871821664394) (lf 1117015861950873696) (lf 86871821664394) (lf 86871821664394)) (node (lf 98530627489893313900199942) (lf 1053965469382164576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621357445551784008) (lf 1117024657037197398) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3440987) (lf 7969714098252183502870) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 954846689523597323) (lf 7453340380972290916390) (lf 581639)) (node (lf 100616656707747) (lf 1080947480969412632) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040714439) (lf 1144014369366540342) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 7305631303900850290696) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 3892674571) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 128649974464540) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 125351037157434) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7969687071156861091852) (lf 3260681) (lf 3260681))) (node (node (lf 100615985504407) (lf 131950724382792) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 1144014372185554998) (lf 17114325175) (lf 17114325175)) (node (lf 1925347) (lf 8855392030659290234956) (lf 1925347) (lf 1925347)) (node (lf 3277113) (lf 7969687075554907602964) (lf 3277113) (lf 3277113))) (node (node (lf 2080595991) (lf 1144050653250650123) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 981884780365135916) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 9372063005305799114848) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 7453340372176197894166) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155655) (lf 3391859) (lf 7010501423015074758682) (lf 155655)) (node (lf 10625756950164884619280) (lf 918826693161484312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113813212455107) (lf 136347495497772) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324303) (lf 1071944680499691552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1138699) (lf 100064886702108) (lf 8560262135479863541828) (lf 1138699)) (node (lf 1044931881915957412) (lf 1116976278525362200) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1008921229322190992) (lf 1053942375477067830) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040055) (lf 7453367386077380771848) (lf 2040055) (lf 2040055))) (node (node (lf 14027071633) (lf 100064618414134) (lf 14027071633) (lf 14027071633)) (node (lf 483379) (lf 1117009263874179100) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 954875276826345544) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7969741114352389636108) (lf 3195163) (lf 3195163))) (node (node (lf 5972893717) (lf 1080980468130512980) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 954875282463555660) (lf 14161600707) (lf 14161600707)) (node (lf 127558718357668) (lf 1144030862041071700) (lf 127558718357668) (lf 127558718357668)) (node (lf 3342663) (lf 7969741118750436147220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 3473789) (lf 7674728324857902694426) (lf 1204363)) (node (lf 12013838499) (lf 1008889885857513496) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1080987063388209196) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 6272559592575707807752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000834017446539126980612) (lf 136347495137287) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128654538793098) (lf 11274879004) (lf 128654538793098) (lf 128654538793098)) (node (lf 48933972254741) (lf 8855464076158700388406) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712007896) (lf 6272559594774731063308) (lf 16712007896) (lf 16712007896))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1080992560946429980) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114554575) (lf 119852807929928) (lf 17114554575) (lf 17114554575)) (node (lf 3309861) (lf 7674737324360576057356) (lf 3309861) (lf 3309861))) (node (node (lf 7969714099905612644488) (lf 1008926169741606923) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 123156577386582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787955398) (lf 1008926169741606998) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3473749) (lf 8781587009179482718228) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 83571943768088) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 92370051022980) (lf 83567716024344) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449747535) (lf 1080963973643714614) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 7969669054559328321544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187975) (lf 123156577386507) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 100060390408220) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419557713788950) (lf 131948912115770) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 116558434312324) (lf 136348770959418) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 139649252048940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101206689) (lf 1144037459110920264) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7674521155976508391444) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 1053967666459263076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027664488512300269574) (lf 1080989266169692260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 9371954915616207143002) (lf 16175145189) (lf 16175145189)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 83572212547608) (lf 7305793449980110340134) (lf 1630343)) (node (lf 12282306727) (lf 918817892639277080) (lf 12282306727) (lf 12282306727)) (node (lf 53331750395977) (lf 8412634131997808754742) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651140118577370775602) (lf 6493992579054663139336) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 2214731789) (lf 112159514787884) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 116553870278684) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972287513) (lf 1053962166686400570) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 819738705199775878) (lf 112159514869836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551833759) (lf 123156577386554) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 1144026463994560588) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 6272613642368306118676) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 819738698689249304) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 1116992771199516716) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355992209000575549482) (lf 9372026978707803340900) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3309929) (lf 7453367393773962166294) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7305658335394219212826) (lf 286739)) (node (lf 15100813471) (lf 1008898685709058072) (lf 15100813471) (lf 15100813471)) (node (lf 129206375243971) (lf 1117004865827602476) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735787) (lf 936856482887630916) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 614411) (lf 112159514787868) (lf 7969930299621600002122) (lf 614411)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7674737322161552801800) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 100064618528822) (lf 1543675923) (lf 1543675923)) (node (lf 100067571941522) (lf 131948912230428) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558312547386998810) (lf 1026932871938015304) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3440925) (lf 7674611223571009454092) (lf 3440925) (lf 3440925))) (node (node (lf 5972893705) (lf 1144030862913814612) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 1080976072030158924) (lf 1613893) (lf 1613893)) (node (lf 16577847529) (lf 9150566961834990714964) (lf 16577847529) (lf 16577847529)) (node (lf 3342667) (lf 7969759133148945661972) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7674728328156437577760) (lf 1597587)) (node (lf 15235080355) (lf 819738698957897752) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 1117018059967332396) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 7453151213295266594824) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 11274649607) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 119858042454044) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 9150639002936354357302) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1007675) (lf 7305577262904345001996) (lf 1007675) (lf 1007675))) (node (node (lf 46731190542357) (lf 116553870163979) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1144050653250650140) (lf 135801968320663) (lf 135801968320663)) (node (lf 139653010899102) (lf 131948912230472) (lf 139653010899102) (lf 139653010899102)) (node (lf 3260711) (lf 8560226075896518934540) (lf 3260711) (lf 3260711))) (node (node (lf 972865490711117960) (lf 1080983766665396314) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 954875284410613892) (lf 136350717116502) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365787725990) (lf 1080987063388209238) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3408215) (lf 6125012669280108625942) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 819738698689216523) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 125355399856260) (lf 1116976278525132824) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 954863182198407222) (lf 14027448523) (lf 14027448523)) (node (lf 132507124760752) (lf 6272586614173472079880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302667) (lf 131952670728304) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 981884780365135900) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1080976068271767610) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 112159514787912) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 954863187835650102) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1144039658134208584) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 6125012668180596998164) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1117021361723605098) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145129) (lf 9150666044325327929434) (lf 16175145129) (lf 16175145129)) (node (lf 3473761) (lf 7674593214670058078230) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205138888510980100) (lf 1026904284635267083) (lf 8560081977201117233194) (lf 9740205138888510980100)) (node (lf 6715398561535624495238) (lf 954846689658306584) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553310987325458780586000) (lf 9371864823832450269238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7674584199774221926408) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 119856096297004) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 125351037042716) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769369) (lf 1117015860944044090) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 7453205258689818394636) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 1117004865827602439) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243169) (lf 136350717116474) (lf 12819243169) (lf 12819243169)) (node (lf 1603338648727339076) (lf 8855464088253328293964) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162431) (lf 7453205263087864905748) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 83568655302680) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 119852807700524) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962027) (lf 9372063010803357253738) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 7969930271034297679894) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 7305676349792728727578) (lf 1106053)) (node (lf 15100813457) (lf 1116985076766146584) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 1144030862041055276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 5903588682303826657288) (lf 16175194319) (lf 16175194319))) (node (node (lf 1663115) (lf 119852807454731) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 9150611964845915668504) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 9150566945342316298294) (lf 14698586323) (lf 14698586323)) (node (lf 8121147481) (lf 7969930263337716285448) (lf 8121147481) (lf 8121147481))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1026943867054456860) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 116554004594760) (lf 14698504347) (lf 14698504347)) (node (lf 3178785) (lf 7969786150348663422988) (lf 3178785) (lf 3178785))) (node (node (lf 88520954929289) (lf 123154631229526) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042054213) (lf 981901278274338900) (lf 55531042054213) (lf 55531042054213)) (node (lf 15637995687) (lf 9150593983432754987092) (lf 15637995687) (lf 15637995687)) (node (lf 3178833) (lf 7674728321559367811092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 3506559) (lf 7674593222366639472676) (lf 872488965)) (node (lf 1351717) (lf 819738700836945944) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 100060390441014) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 5682272789415183171592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 11275395144) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 136350717116444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307415701) (lf 9372062982216054931510) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 8559955859918876213260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 119852807700491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986125593821334) (lf 112161460944940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 1026940568519524424) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839556) (lf 1080983768611553370) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454227529) (lf 1117018059967332438) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277145) (lf 7305604289999667413014) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 83571943997464) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 1324083581831888902) (lf 981868287690866712) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13893198023) (lf 1026920777310076982) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453178234893030866952) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 136350717116427) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1116992771199516700) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 1053958868151468090) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 123154362794056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11732696719070564040734) (lf 1026920781873709110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876195) (lf 1144046255204073544) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 1144042957541720170) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 100060390408236) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 9150612004428334268512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375461) (lf 7010528442413815775254) (lf 3375461) (lf 3375461)))) (node (node (node (lf 92918464454789) (lf 1116976279532273688) (lf 8560262121186212380714) (lf 92918464454789)) (node (lf 97318121824393) (lf 8634031073187070640152) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 8412670160794827784246) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 128652189450284) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 139646433034268) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493337) (lf 1117018059967332410) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 2214797335) (lf 116554004594699) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 11274993736) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 9150666036628746534988) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 1053925882802176024) (lf 1564831) (lf 1564831)) (node (lf 50033081294923) (lf 139646432919596) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857656139946) (lf 738667312957390860) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7969714100451206758426) (lf 155653)) (node (lf 10625473221738958618640) (lf 819747501359153176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291179273090748661770) (lf 125351037042732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 972858891627593748) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 756683911430455428) (lf 11275427868) (lf 8560199085085080240196) (lf 756683911430455428)) (node (lf 128104447385737) (lf 1008889885857857560) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 981884780365398070) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800631) (lf 7305703361494888349704) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 136348770959404) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026295952) (lf 1008922871206674460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136354006204568) (lf 1117024657037197370) (lf 136354006204568) (lf 136354006204568)) (node (lf 3277079) (lf 7231871351402665394188) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 1026937269984591883) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 131952670539848) (lf 14161584323) (lf 14161584323)) (node (lf 127558718603428) (lf 1053958868151484500) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227975) (lf 7969732111551181389844) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 3391869) (lf 7305766421785276301338) (lf 1204359)) (node (lf 2886000675) (lf 954846689523761176) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1008926169741606956) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 5682263782215928414216) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 125353654517788) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 9372062965723380514840) (lf 129204361715875) (lf 129204361715875)) (node (lf 981901281160872082) (lf 9150593966940080570422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712122600) (lf 5903624713299868942348) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161207443) (lf 1116992771199516679) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1080989262411497500) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101288607) (lf 1080980466318344264) (lf 15101288607) (lf 15101288607)) (node (lf 3326241) (lf 7674728317161321299980) (lf 3326241) (lf 3326241))) (node (node (lf 119307280490633) (lf 136347495612427) (lf 119307280490633) (lf 119307280490633)) (node (lf 125907840311491) (lf 1117009267095699540) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847463) (lf 9150666041026793046100) (lf 16577847463) (lf 16577847463)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 92369178386456) (lf 8560054952304818077732) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8855256894083166552088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 1008906378532044854) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 7305586267904576503816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647215) (lf 11275427926) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 123151745122332) (lf 7449485359) (lf 7449485359)) (node (lf 118761551593620) (lf 123151745351738) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114718399) (lf 6493929530858903093260) (lf 17114718399) (lf 17114718399))) (node (node (lf 116558434312338) (lf 128652189450298) (lf 116558434312338) (lf 116558434312338)) (node (lf 171531867439128) (lf 128654135607340) (lf 171531867439128) (lf 171531867439128)) (node (lf 1585320401054597152) (lf 1053965465221333064) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 7231799298206673846292) (lf 3522861) (lf 3522861))) (node (node (lf 981871590588432522) (lf 1117015860944044043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027628456416746422278) (lf 1080987067146436704) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621361843598295112) (lf 1144046255204073558) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3473755) (lf 6125057705276382412822) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 954846693215076376) (lf 7674701309857208188966) (lf 1122439)) (node (lf 11342766243) (lf 1116976278525247512) (lf 11342766243) (lf 11342766243)) (node (lf 1958095) (lf 7822338321638029361206) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 7674566185375712411656) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 9328607276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 136347495383068) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 131948912230458) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 8781343810401557757964) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 136348502523976) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 11274879034) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 9150539935839179931724) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 8781343814799604269076) (lf 3309881) (lf 3309881))) (node (node (lf 4228112411) (lf 1144050654123114616) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 1008906378532012076) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 8855491123045232099428) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 7674701301061115166742) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 7305649328194964455450) (lf 155659)) (node (lf 10625756950164750401552) (lf 954855490180513816) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 120410416455883) (lf 139646433034284) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143666798638) (lf 891802894427799588) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 106507) (lf 3892543499) (lf 7969930297422576746566) (lf 106507)) (node (lf 1044928033423917192) (lf 1143997876692238360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080978823360118928) (lf 1080963973643943990) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130743) (lf 7674728314962298044424) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 100064886849590) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1144030862041055260) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 112155958018120) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 8781397853597086302220) (lf 3277083) (lf 3277083))) (node (node (lf 2214797321) (lf 1117009263874179079) (lf 2214797321) (lf 2214797321)) (node (lf 15235342531) (lf 112161461026892) (lf 15235342531) (lf 15235342531)) (node (lf 16040927459) (lf 8265123246295321624660) (lf 16040927459) (lf 16040927459)) (node (lf 3162443) (lf 8560036929110215540756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 3506557) (lf 8560172040397571784730) (lf 1335435)) (node (lf 15235063971) (lf 1026904284635430936) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 1117015860944044076) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114718415) (lf 6493920521460625080328) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017453136398098442) (lf 136347495137291) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 128654337392778) (lf 112161460944924) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522516036) (lf 9150611981338590085174) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 1144014370239397942) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1117021358502264860) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114554527) (lf 123151745466440) (lf 17114554527) (lf 17114554527)) (node (lf 3162407) (lf 8781541968785162420236) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711134356) (lf 1008926172627337306) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907840311429) (lf 125355600674902) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787955366) (lf 1080983764853276758) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3490133) (lf 8560262109091584475156) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 83565836697611) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 125355601207458) (lf 981868287690752024) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302214727) (lf 1116992771199549494) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957392) (lf 5903651732698609958920) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302673) (lf 125355600994404) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 918834384642424860) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 136347495497786) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7674521151578461880332) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 139646432919563) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 100066832891958) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622460577) (lf 1053967664244621384) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 1080989264223535204) (lf 18143888236565) (lf 18143888236565)) (node (lf 13893165251) (lf 1117018063188721764) (lf 13893165251) (lf 13893165251)) (node (lf 16712016101) (lf 8855464095949909688410) (lf 16712016101) (lf 16712016101)) (node (lf 3375457) (lf 8781388851895389683734) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 981868287690473483) (lf 7674728331454972461094) (lf 1122313)) (node (lf 11745419427) (lf 8412634115505134338072) (lf 11745419427) (lf 11745419427)) (node (lf 62127843418185) (lf 8633995060882726027318) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7231862342004387381256) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 116553870049291) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 5771952156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426865689) (lf 1117012562409111610) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 7010483400919983849484) (lf 3293453) (lf 3293453))) (node (node (lf 819742003801809030) (lf 981896878281670732) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 125355600674874) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 9150566957436944203852) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 83566776254488) (lf 12819112095) (lf 12819112095)) (node (lf 48933166948361) (lf 1144014369366392876) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992209000575352874) (lf 9372063007504822370404) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3342697) (lf 7674728322658879438870) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 7453232287984164061210) (lf 548883)) (node (lf 10805780625) (lf 1026913084218572824) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 1144026463994478636) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 1044953869060997208) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155211) (lf 116557292929052) (lf 8560262142076933308496) (lf 1155211)) (node (lf 25841543503907) (lf 9150593950447406153752) (lf 25841543503907) (lf 25841543503907)) (node (lf 5839167571) (lf 8412697182392592056374) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7969885227341442498568) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 100064886964278) (lf 1812111379) (lf 1812111379)) (node (lf 417813) (lf 136347495612444) (lf 417813) (lf 417813)) (node (lf 12765696388194831515674) (lf 1053954470104891464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473693) (lf 7969759128750899150860) (lf 3473693) (lf 3473693))) (node (node (lf 88520954929301) (lf 119856096297046) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530236715075) (lf 1117004869049188428) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927431) (lf 8412724220483030745172) (lf 16040927431) (lf 16040927431)) (node (lf 3440973) (lf 7969786154746709934100) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 3408255) (lf 8560172043696106668064) (lf 1597603)) (node (lf 12013887651) (lf 819738699897421848) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 1117021358502264876) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 7674512142180183867400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112159850864778) (lf 11275427884) (lf 112159850864778) (lf 112159850864778)) (node (lf 26941055082509) (lf 123156577386524) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 9371999931821271629878) (lf 119311307530437) (lf 119311307530437)) (node (lf 3113082) (lf 7453151215494289850380) (lf 3113082) (lf 3113082))) (node (node (lf 5704458261) (lf 116557561364538) (lf 5704458261) (lf 5704458261)) (node (lf 855784546461073558) (lf 100066832859180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1144037465285836958) (lf 136347495612488) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3309863) (lf 8781587004781436207116) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 139649252048982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365385072806) (lf 1117015860944044118) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3424599) (lf 6272586621870053474326) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 819738704393715736) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 125355601207428) (lf 918817891968155672) (lf 125355601207428) (lf 125355601207428)) (node (lf 14027448519) (lf 100061330079798) (lf 14027448519) (lf 14027448519)) (node (lf 132506722107568) (lf 6493947543058389352456) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1433739) (lf 131952670539787) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1008906378532012060) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1117004865827602490) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 47832446984211) (lf 116557561364552) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732412989545260630046) (lf 100066833121334) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 1080992560946430024) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 6272586620770541846548) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 1080992562758418538) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259987013) (lf 1117024660258488432) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016041) (lf 9372026973210245202010) (lf 16712016041) (lf 16712016041)) (node (lf 3490145) (lf 7969741119849947774998) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143286557491204) (lf 1026904287253135384) (lf 8781505956480817807402) (lf 9740205143286557491204)) (node (lf 97318121824421) (lf 8043735262827291246616) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901283135817486237712) (lf 954863182332723254) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 6494001586253917896712) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 123151745122315) (lf 3288604689) (lf 3288604689)) (node (lf 1369155862660481040) (lf 128649974579228) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526426767385) (lf 1144037459110920250) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 7674566187574735667212) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 1117004865827602443) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450145) (lf 139649252048954) (lf 1450145) (lf 1450145)) (node (lf 1603338648727339044) (lf 9150611993433217990732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244351) (lf 7674566191972782178324) (lf 3244351) (lf 3244351))) (node (node (lf 1302683) (lf 981868287690506264) (lf 1302683) (lf 1302683)) (node (lf 57729796874249) (lf 123151745237036) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 9372063014101892137072) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506539) (lf 6051252716781923729434) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7969759136447480545306) (lf 1138821)) (node (lf 1008894837821472912) (lf 1144006674530418712) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 123151745466412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 7231754255613330292744) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 119856096296988) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 9371972893730832941080) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 9371927874227233570870) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 8560226073697495678984) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 1053965465221333020) (lf 4228309031) (lf 4228309031)) (node (lf 120410684874907) (lf 981901273039798344) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 8560081960708442816524) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394327) (lf 125353654517846) (lf 119307817394327) (lf 119307817394327)) (node (lf 55530236715013) (lf 1008922876038611028) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040878279) (lf 8855464092651374805076) (lf 16040878279) (lf 16040878279)) (node (lf 3211601) (lf 7453376399873705295892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 3020202019) (lf 8043600154838469885976) (lf 3020202019) (lf 3020202019)) (node (lf 936861435992506508) (lf 918834384642457654) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792662138960) (lf 5903633718300100444168) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647185) (lf 11275427912) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 139649252048924) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 112155286896698) (lf 118761551708356) (lf 118761551708356)) (node (lf 1720444884832141374) (lf 8781316788803793485836) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 117108257235091) (lf 119856096297018) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220062870) (lf 116559507521580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287299617) (lf 1053962166686400584) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 6124994653782087483412) (lf 3375405) (lf 3375405))) (node (node (lf 85232590831888008332066826) (lf 1026943869671735392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 1117012565630582874) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1144039658134208598) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293529) (lf 7969687076654419230742) (lf 3293529) (lf 3293529)))) (node (node (node (lf 73735) (lf 83572212432920) (lf 8560262117887677497380) (lf 73735)) (node (lf 1324087979878400006) (lf 1008889885857742872) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1695947) (lf 1053942375476953142) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 7969687068957837836296) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 136350717272184) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1144014369366392860) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 1117009263874179130) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 123154631229512) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251522628260181950494) (lf 1053942379637981238) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772459235) (lf 1144050653250650184) (lf 15772459235) (lf 15772459235)) (node (lf 3178809) (lf 7305604288900155785236) (lf 3178809) (lf 3178809))) (node (node (lf 2214846491) (lf 1117024658043895920) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 918834384642424876) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803241) (lf 9371972933313251541088) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391845) (lf 7674611229068567592982) (lf 3391845) (lf 3391845)))) (node (node (node (lf 92919001325701) (lf 1116976279800709144) (lf 7969876242132420296752) (lf 92919001325701)) (node (lf 128104984289447) (lf 8855392002071987912728) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178595533) (lf 8634031089679745056822) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523817079) (lf 6494019600652427411464) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 131950724382764) (lf 10805715085) (lf 10805715085)) (node (lf 11879653521) (lf 1008918473160097820) (lf 11879653521) (lf 11879653521)) (node (lf 136903762026649) (lf 1144039658134208570) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227925) (lf 7969732107153134878732) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233367) (lf 116557561380948) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 119858042454088) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 9372062994310682837068) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1080947480969052184) (lf 1318945) (lf 1318945)) (node (lf 50032947060803) (lf 116553870278700) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857655943338) (lf 936825696562053132) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 7231844337501482516506) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 6272631660065350516762) (lf 286725)) (node (lf 87046200935750735069642768) (lf 92369177755672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385855918090) (lf 128649974579244) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 792721503602212896) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 756688309476966532) (lf 2953019403) (lf 7969930296323065118788) (lf 756688309476966532)) (node (lf 128104984289417) (lf 1026904284635775000) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353681) (lf 1008906378532274230) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 7453277314084833198088) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 100059450884107) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1026937269984591900) (lf 1466419) (lf 1466419)) (node (lf 136354476007576) (lf 1144046255204073530) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293463) (lf 7305658327697637818380) (lf 3293463) (lf 3293463))) (node (node (lf 2214797333) (lf 1026937272601968724) (lf 2214797333) (lf 2214797333)) (node (lf 15235326147) (lf 136350717116488) (lf 15235326147) (lf 15235326147)) (node (lf 1044961022799544484) (lf 1080980466318360660) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260743) (lf 8781388850795878055956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 3416479) (lf 7969849208440028119066) (lf 1335431)) (node (lf 11208532131) (lf 83568655433752) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1080983764853276716) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 5903624711100845686792) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 128652189450268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95668988559498) (lf 11274649628) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 6051198665889813790732) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1117018059967332380) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114603727) (lf 1117009263874179144) (lf 17114603727) (lf 17114603727)) (node (lf 3195173) (lf 7969876222341210996748) (lf 3195173) (lf 3195173))) (node (node (lf 119307817394313) (lf 136348770959446) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377182403) (lf 1144030864859971668) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040648871) (lf 9372026969911710318676) (lf 16040648871) (lf 16040648871)) (node (lf 3391829) (lf 7969903248337021779988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 92369177477131) (lf 7305703376888051138596) (lf 4630683653)) (node (lf 125905424130211) (lf 9150404799263056248856) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465227) (lf 1026920777309962294) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 7453160220494521352200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590002182) (lf 119858042855514) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 136347495268380) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 125351037042746) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271870) (lf 7010438364923710062604) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954846693886673028) (lf 131950724382778) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 131952670539820) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 1080987063388209224) (lf 15101272273) (lf 15101272273)) (node (lf 3178801) (lf 7305586274501646270484) (lf 3178801) (lf 3178801))) (node (node (lf 119857371897994) (lf 1117015862219309152) (lf 119857371897994) (lf 119857371897994)) (node (lf 12027664485213765386246) (lf 1117015864165466208) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621361844068098120) (lf 1144050653250650198) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490139) (lf 7010501420816051503126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 83571944112152) (lf 8560145025396877279270) (lf 1237127)) (node (lf 100617059377319) (lf 1143997876692123672) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 8043699250522946633782) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7969714090555602108424) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 9060286508) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 139646432919580) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 136347495612474) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 6051252709085342334988) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 136348770959432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 116559507521594) (lf 17114325151) (lf 17114325151)) (node (lf 1859747) (lf 1008918473160179788) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 6051252713483388846100) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 92369177509912) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1026920777309929516) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 9150639028225121796196) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178857) (lf 8560145016600784257046) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 7969732114849716273178) (lf 286731)) (node (lf 10805829785) (lf 92369177985048) (lf 10805829785) (lf 10805829785)) (node (lf 129206509478091) (lf 112155958018092) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503584177088541343790) (lf 936838890701586468) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 221195) (lf 9328607260) (lf 8560226107782356140102) (lf 221195)) (node (lf 1044931881915957384) (lf 8412697165899917639704) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898670224) (lf 1116992771199778870) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2089207) (lf 7969876220142187741192) (lf 2089207) (lf 2089207))) (node (node (lf 7674638256168252833928) (lf 954863182198259723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 119852807929884) (lf 12282388643) (lf 12282388643)) (node (lf 1558312547387064394) (lf 981896874993221704) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293467) (lf 7010528436916257636364) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233353) (lf 1117009263874179083) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 1008918477992099916) (lf 14161633475) (lf 14161633475)) (node (lf 15638225095) (lf 8412697198885266473044) (lf 15638225095) (lf 15638225095)) (node (lf 3195211) (lf 8781397857995132813332) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 3539325) (lf 8560262112390119358490) (lf 1597579)) (node (lf 11476983971) (lf 1116976278525018136) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 1144037459110920236) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114718383) (lf 7231790284410349322248) (lf 17114718383) (lf 17114718383))) (node (node (lf 112709673787525) (lf 136348770959388) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 116559507521564) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 9371972910223507357750) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007723) (lf 7010429357724455305228) (lf 1007723) (lf 1007723))) (node (node (lf 1946329107) (lf 4832313355) (lf 1946329107) (lf 1946329107)) (node (lf 135802505322663) (lf 1117024657037197340) (lf 135802505322663) (lf 135802505322663)) (node (lf 139653010899150) (lf 125351037157448) (lf 139653010899150) (lf 139653010899150)) (node (lf 3211559) (lf 7969903243938975268876) (lf 3211559) (lf 3211559))) (node (node (lf 972861642219094152) (lf 1026940571136852058) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377182341) (lf 128654135607382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071984269831225510) (lf 1117012562409111638) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3539285) (lf 5903651740395191353366) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 83572212203544) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 1026913085091496068) (lf 1026904284635545624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449731147) (lf 1144014369366425654) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957360) (lf 6051225685288554807304) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1433745) (lf 128654135877738) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 954863182198259740) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 139646433034298) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 8781325796003048243212) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 139647305891898) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104749883086422042) (lf 100066833006646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709555343520) (lf 1080989262411497544) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326257) (lf 8781325800401094754324) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 1117018060974129252) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 1144039660952993892) (lf 113263053914246) (lf 113263053914246)) (node (lf 15638241449) (lf 9150612001129799385178) (lf 15638241449) (lf 15638241449)) (node (lf 3408225) (lf 7305658333195195957270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 981868290979348504) (lf 7674737338654227218470) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 9150503878454858579992) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192781) (lf 8855355989767643299894) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7305649318299359805448) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 116557561364524) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497452) (lf 119852807815196) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526963769417) (lf 1144034160575987770) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7231844329804901122060) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 1008918476045942860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564849) (lf 128654135607354) (lf 1564849) (lf 1564849)) (node (lf 57731139264581) (lf 8855446073854818779212) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 7231844334202947633172) (lf 3506491) (lf 3506491))) (node (node (lf 1319071) (lf 83567715778584) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 4832313388) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355992207350703931434) (lf 9150666053121420951658) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3359083) (lf 7674737329858134196246) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 7969741122048971030554) (lf 548899)) (node (lf 123705863905425) (lf 1053934681982844952) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314800843) (lf 116554004594732) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 5460866824533992112136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 116557561364508) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 9371954879332323426328) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 8634058111277509328950) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 8560181037701221892104) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 303125) (lf 1080983764853276700) (lf 303125) (lf 303125)) (node (lf 14698569931) (lf 1080976068271767624) (lf 14698569931) (lf 14698569931)) (node (lf 3490077) (lf 8560054939110678544396) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 123154362794070) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 1144026466813460556) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927399) (lf 8634085149367948017748) (lf 16040927399) (lf 16040927399)) (node (lf 3457357) (lf 7305793440084505690132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 7527091320773662916632) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 1117024657037197356) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 7969660047360073564168) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112159649513604) (lf 100066833522742) (lf 112159649513604) (lf 112159649513604)) (node (lf 1351106279510458404) (lf 125355600674844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307530389) (lf 9150666024534118629430) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 7674512144379207122956) (lf 2089087) (lf 2089087))) (node (node (lf 1946329093) (lf 5771837451) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974220161190) (lf 11274764332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139653010800798) (lf 139646433149000) (lf 139653010800798) (lf 139653010800798)) (node (lf 3326247) (lf 8560262104693537964044) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 1117012563684425818) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276495052932) (lf 1008926174573494362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1144037459110920278) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 6493947550754970746902) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 83566776221707) (lf 7453376408669798318116) (lf 11074183301)) (node (lf 1368103) (lf 954846689523990552) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 981884780365283382) (lf 1712335) (lf 1712335)) (node (lf 1007735) (lf 7010456377123196321800) (lf 1007735) (lf 1007735))) (node (node (lf 1695883) (lf 136350717116423) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1053942375476805660) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1144026463994478650) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 9328836680) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070832541726) (lf 981884785599922230) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6778806307) (lf 1117021358502264904) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 6493947549655459119124) (lf 3473717) (lf 3473717))) (node (node (lf 1279038238836817932) (lf 1117021358502264843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 1144046258022760560) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 9372063002007264231514) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 1053925885017407512) (lf 7453367404769078444074) (lf 9740205143287027277830)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 8043735279319965663286) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 123154631229484) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 131948912115740) (lf 11879702697) (lf 11879702697)) (node (lf 103972048137830297449857048) (lf 1053967664244621370) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 1117004867103031372) (lf 1677910037) (lf 1677910037)) (node (lf 12752126112) (lf 112161460944968) (lf 12752126112) (lf 12752126112)) (node (lf 1603336999258325028) (lf 9371972922318135263308) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 7969714097152671875092) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 1008889885857382424) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 128649974464556) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207851638955) (lf 738665113934135304) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539307) (lf 6125039693076896153626) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7231916395095520575514) (lf 1204357)) (node (lf 1335331) (lf 819738698689380376) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 131948912230444) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735759) (lf 7453115184498247565320) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217707533) (lf 123151744991243) (lf 42334217707533) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 9150638986443679940632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 8412724203990356328502) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 8560262102494514708488) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161191059) (lf 1053942377423388726) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 1080987063388209180) (lf 4228309015) (lf 4228309015)) (node (lf 120410617757850) (lf 1008922871206674504) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 8781442889593360089100) (lf 3244321) (lf 3244321))) (node (node (lf 119307280507017) (lf 128652189450326) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042086981) (lf 1026937274548125780) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878247) (lf 9150611997831264501844) (lf 16040878247) (lf 16040878247)) (node (lf 3244369) (lf 7674737328758622568468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 83571943637016) (lf 7305676355290286866468) (lf 2483101701)) (node (lf 3020201989) (lf 8264961083723387158552) (lf 3020201989) (lf 3020201989)) (node (lf 114362968260748) (lf 954863182198292534) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792662138928) (lf 6272568599774962565128) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253963) (lf 112161461461068) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 100059182366748) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 116553870278714) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783983) (lf 5682272791614206427148) (lf 17114783983) (lf 17114783983))) (node (node (lf 117108257235077) (lf 123154631229498) (lf 117108257235077) (lf 117108257235077)) (node (lf 450585) (lf 11274993708) (lf 450585) (lf 450585)) (node (lf 193520556769360) (lf 1080983764853276744) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391789) (lf 6272568606372032331796) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897410068490) (lf 1053965467436007520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 47833655337027) (lf 1144034163394855002) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642313) (lf 1080992560946430038) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 8559982887014198624278) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 918817896196046872) (lf 7010528451209908797478) (lf 188423)) (node (lf 1324087980348203014) (lf 1026904284635660312) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 16040714443) (lf 1080963973643829302) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 8559982879317617229832) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 139649252155518) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 4832313372) (lf 16040452267) (lf 16040452267)) (node (lf 48934106505241) (lf 1144030862041055290) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 125353654517832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 1080963977402253366) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 954875276960628812) (lf 15369789635) (lf 15369789635)) (node (lf 3211577) (lf 7453178241490100633620) (lf 3211577) (lf 3211577))) (node (node (lf 2214846487) (lf 1117024658312331376) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 954863182198259756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449384) (lf 9150639026026098540640) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424613) (lf 7305703369191469744150) (lf 3424613) (lf 3424613)))) (node (node (node (lf 92919001391241) (lf 1143997877296545816) (lf 7674737355146901635140) (lf 92919001391241)) (node (lf 128104447402121) (lf 9150539907251877609496) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 8855392018564662329398) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 136347495268359) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 1117004865827602460) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930329) (lf 1080992560946430010) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 8560027917512914272268) (lf 3162391) (lf 3162391))) (node (node (lf 1677910025) (lf 981901273039798283) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 123156577386568) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 981901273039814740) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 7010501419716539875348) (lf 3195205) (lf 3195205))) (node (node (lf 53328528793629) (lf 1116976278524887064) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 5771952172) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207784521898) (lf 1044912087619141644) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 7305631313796454940698) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 6493992588950267789338) (lf 548869)) (node (lf 10625756950164884652048) (lf 92369177870360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 131948912115756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 936836691678330912) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 756688309946753158) (lf 9328492572) (lf 8560226106682844512324) (lf 756688309946753158)) (node (lf 792726454291169416) (lf 1080947480969527320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898670284) (lf 1026920777310191670) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 100064886734902) (lf 11879587985) (lf 11879587985)) (node (lf 450611) (lf 1080980466318344220) (lf 450611) (lf 450611)) (node (lf 1117015867454554264) (lf 1144050653250650170) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326231) (lf 7674593209172499939340) (lf 3326231) (lf 3326231))) (node (node (lf 1677893641) (lf 1053958870366240852) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 139649252048968) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 1117009263874195540) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293511) (lf 7305658332095684329492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 3441021) (lf 8560145018799807512602) (lf 1597575)) (node (lf 11476967587) (lf 981868287690637336) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1117012562409111596) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 6051198663690790535176) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000833945388945089052676) (lf 131950724382748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981793255562) (lf 100066832859164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 8634103147273783115830) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708339416) (lf 6124985642184786214924) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1144039658134208540) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603679) (lf 1144030862041055304) (lf 17114603679) (lf 17114603679)) (node (lf 3227941) (lf 8560172032700990390284) (lf 3227941) (lf 3227941))) (node (node (lf 720660063086346376) (lf 139647305891926) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 119858042454102) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577519783) (lf 9372062998708729348180) (lf 16577519783) (lf 16577519783)) (node (lf 3424597) (lf 7969930269934786052116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 92369178419224) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 125905424130181) (lf 9371765728147973521432) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465223) (lf 1053942375476838454) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7674521149379438624776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187979) (lf 123156577706080) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 100059450884124) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788998) (lf 128649974579258) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 136347495383051) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 136350717116460) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272225) (lf 1117015860944044104) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 7453160227091591118868) (lf 3211569) (lf 3211569))) (node (node (lf 119857170497674) (lf 1144037459715145824) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027664488512367419398) (lf 1144037461929738336) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13282196226605860028488) (lf 9150593986731289870426) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3539291) (lf 7305649325995941199894) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 83568655269899) (lf 8781505954281794551846) (lf 1368199)) (node (lf 11745435815) (lf 7822338305145354944536) (lf 11745435815) (lf 11745435815)) (node (lf 62128917192783) (lf 8265060179407863906358) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 9328721964) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 112155286896668) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426865737) (lf 1026940568519524410) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 711652314142883974) (lf 954875280517398604) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551833775) (lf 11274993722) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 1117004865827684428) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 83565836730392) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 1080963973643681836) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549514) (lf 9150666049822886068324) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3228009) (lf 7305793441184017317910) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 6272640667264605274138) (lf 548875)) (node (lf 123705863954585) (lf 981877087944785944) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410282221763) (lf 1080976068271767596) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194347) (lf 1044925281758674980) (lf 16175194347) (lf 16175194347))) (node (node (lf 352267) (lf 9328721948) (lf 8560262136579375169606) (lf 352267)) (node (lf 1044931881915941000) (lf 8855419023669752184856) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1080987069898653840) (lf 1144014369366655030) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783927) (lf 8560172030501967134728) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 123151745466396) (lf 12282388627) (lf 12282388627)) (node (lf 1558312547387064346) (lf 1008918473160097864) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389))) (node (node (lf 5972959257) (lf 1117009265149542484) (lf 5972959257) (lf 5972959257)) (node (lf 15235375299) (lf 1026932876501614668) (lf 15235375299) (lf 15235375299)) (node (lf 15638225063) (lf 8855419056655101018196) (lf 15638225063) (lf 15638225063)) (node (lf 3244363) (lf 7305676346494193844244) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 3359103) (lf 7305793446681575456800) (lf 1335443)) (node (lf 12013854883) (lf 1143997876691894296) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 1080989262411497516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762365821102) (lf 7305577260705321746440) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 79174300680324) (lf 139647305891868) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055131661) (lf 11274993692) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 8855491097756464660534) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 1946361877) (lf 9328721978) (lf 1946361877) (lf 1946361877)) (node (lf 135802505322647) (lf 1144046255204073500) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159933730974) (lf 128649974693960) (lf 123159933730974) (lf 123159933730974)) (node (lf 3227943) (lf 7969930265536739541004) (lf 3227943) (lf 3227943))) (node (node (lf 972865490711134344) (lf 1053962168901124186) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026937276964839618) (lf 131952670539862) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108013066850189478) (lf 1026943867054456918) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3359063) (lf 6051225692985136201750) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 819738704125280280) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 1026913085091496068) (lf 1053925882802421784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449731143) (lf 918834384642572342) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367650955440) (lf 6125012661583527231496) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695889) (lf 131952670539783) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 100061329932316) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 1053954470104891450) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619))) (node (node (lf 47830836387863) (lf 112155286896647) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 918834390816620598) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1117018059967332424) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 6051225691885624573972) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 1117018059967332363) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 1080992564704575594) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081641) (lf 9150639022727563657306) (lf 16712081641) (lf 16712081641)) (node (lf 3440993) (lf 7453232285785140805654) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 1008889885857349643) (lf 7969786166841337839658) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 9371864807339775852568) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192777) (lf 9150503894947532996662) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 7453223270889304653832) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 9328836652) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 123151745351708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287234073) (lf 1026943867054456890) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 7305631306099873546252) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 1080976070084001868) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 131952670539834) (lf 1564833) (lf 1564833)) (node (lf 57731139018789) (lf 9150593979034708475980) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 7305631310497920057364) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 918817891967795224) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 112155286781996) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962059) (lf 9372026982006338224234) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441003) (lf 7674755344256643710998) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7010528444612839030810) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 1080956279747117080) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768067) (lf 1117009263874179116) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114734831) (lf 5682227753418909384712) (lf 17114734831) (lf 17114734831))) (node (node (lf 1400971) (lf 9328836636) (lf 1400971) (lf 1400971)) (node (lf 32438613270563) (lf 8855464059666025971736) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107619411) (lf 8855419040162426601526) (lf 6107619411) (lf 6107619411)) (node (lf 8121147497) (lf 7674755336560062316552) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 1117012562409111580) (lf 169328146415636) (lf 169328146415636)) (node (lf 14698569883) (lf 1117004865827602504) (lf 14698569883) (lf 14698569883)) (node (lf 3522845) (lf 7305703363693911605260) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507029) (lf 123151745466379) (lf 119307280507029) (lf 119307280507029)) (node (lf 55530505183301) (lf 116559507538004) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798343) (lf 8855446078252865290324) (lf 16577798343) (lf 16577798343)) (node (lf 3490125) (lf 7453367392674450538516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 3473791) (lf 7969930276531855818784) (lf 1089541)) (node (lf 8338730055520019054755) (lf 7822239225953552613400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260804) (lf 1144050653250650156) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856716849) (lf 8559955857719852957704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 11275427898) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 131952670539804) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 117112149942421) (lf 9372026953419035902006) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884832141422) (lf 7969660049559096819724) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5704491029) (lf 9328836666) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220161174) (lf 11274879020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139652608147614) (lf 1008926169741606984) (lf 139652608147614) (lf 139652608147614)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1144034161448697946) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1026940573083009114) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 1080989262411497558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227993) (lf 7010456384819777716246) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 83572212318232) (lf 7674737337554715590692) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 83568655663128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040730831) (lf 1008906378532159542) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7305604282303086018568) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 136350717239416) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1080963973643681820) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 1008922871206674490) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 7010456379322219577356) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 119856096297032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719070832476190) (lf 1008906383364194358) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13060772240729089523746) (lf 1117024657037197384) (lf 13060772240729089523746) (lf 13060772240729089523746)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305586188) (lf 1117021359777448042) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933703852103) (lf 1144050656069271672) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388457) (lf 8855464099248444571744) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309923) (lf 8781397859094644441110) (lf 3309923) (lf 3309923)))) (node (node (node (lf 84122371432581) (lf 1080947482781679640) (lf 7674728333653995716650) (lf 84122371432581)) (node (lf 128104447402149) (lf 8412670144302153367576) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461298454544) (lf 8265096208204882935862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 135255098540210) (lf 7305658325498614562824) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436219409) (lf 125353654517804) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 136347495497756) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 1080989262411497530) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768329) (lf 116557292945492) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 116559507521608) (lf 1597507) (lf 1597507)) (node (lf 1603338648727093284) (lf 9150639015030982262860) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309887) (lf 8781370836397368541204) (lf 3309887) (lf 3309887))) (node (node (lf 1302679) (lf 1026904284635299864) (lf 1302679) (lf 1302679)) (node (lf 1663051) (lf 136347495383084) (lf 1663051) (lf 1663051)) (node (lf 130857656139978) (lf 666609718919331852) (lf 130857656139978) (lf 130857656139978)) (node (lf 3162479) (lf 6272613645666841002010) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 7305703371390492999706) (lf 1335429)) (node (lf 2617548835) (lf 83566776385560) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 136347495612460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 7674476113383164837896) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 24740957888517) (lf 123154631229468) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884478223274941366282) (lf 9150666008041444212760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 8634085132875273601078) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 5534689831825006821388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 10403111059) (lf 10403111059)) (node (lf 7986470967) (lf 1117015860944044060) (lf 7986470967) (lf 7986470967)) (node (lf 15101288655) (lf 1026937269984591944) (lf 15101288655) (lf 15101288655)) (node (lf 3277089) (lf 7231979437793722482700) (lf 3277089) (lf 3277089))) (node (node (lf 88520954912905) (lf 131950724382806) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 1053958872312397908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15235342503) (lf 9371972926716181774420) (lf 15235342503) (lf 15235342503)) (node (lf 3293521) (lf 7969885233938512265236) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630585349) (lf 83564762955787) (lf 7453250307880231714852) (lf 4630585349)) (node (lf 6778363941) (lf 8412535036313332006936) (lf 6778363941) (lf 6778363941)) (node (lf 112713499443340) (lf 100061329965110) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792661942320) (lf 6493929528659879837704) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 116559507521547) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 4832198684) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 5771952186) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310388927) (lf 6124994649384040972300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83572884127876) (lf 125351036928011) (lf 83572884127876) (lf 83572884127876)) (node (lf 991287) (lf 123156577386540) (lf 991287) (lf 991287)) (node (lf 193520556769312) (lf 1117012562409111624) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440941) (lf 6493929535256949604372) (lf 3440941) (lf 3440941))) (node (node (lf 120407194820755) (lf 1080987065200279648) (lf 120407194820755) (lf 120407194820755)) (node (lf 47834058006599) (lf 1026943871617892448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098148) (lf 1117021358502264918) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391835) (lf 7674566193072293806102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 954846692946640920) (lf 7305766428382346068006) (lf 319495)) (node (lf 10846928735012479320070) (lf 1053925882802536472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695943) (lf 1116992771199664182) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 7231844327605877866504) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 100064886702124) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 123151745237020) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 119852807929914) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 7674539165976971395084) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 128652189450312) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292319) (lf 1116992774421282870) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 8265096220299510841420) (lf 15369789603) (lf 15369789603)) (node (lf 3227961) (lf 7674539170375017906196) (lf 3227961) (lf 3227961))) (node (node (lf 4228128799) (lf 1144050653250650119) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 100061329932332) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 9150666047623862812768) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 7969786155846221561878) (lf 3457381) (lf 3457381)))) (node (node (node (lf 6198790635083801870468) (lf 1143997877564981272) (lf 7969885260326791331908) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 9371900836136794882072) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 9150539923744552026166) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 7969759126551875895304) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 136348502523948) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 116554004594716) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354476007636) (lf 1117021358502264890) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211543) (lf 6272640659568023879692) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 981901276328181844) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 125355600674888) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1008922871206690900) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 7305649324896429572116) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 1143997876691763224) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 119852807815212) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071985919098699946) (lf 738671711003901972) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375473) (lf 7453205266386399789082) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p40071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e063c0878d903e1e328bec09705a2038a20ec09908391bb602d80c50dda207436d8071000a479a3c1c0c522fa055a378c0c50dda1bc440e880f0db61e0c03780070781480e195836a883f026420f520180ce0b4c07151ffa34e08228fec4550a6d47ee1919166a3f30c8c8d245e18bc242d2054c039015147b6077844b23d947de17890f522b547ce222805b06fa47ca8fac05b23e70f6c1e151f1a3e203128b0d161018947c637886df00e11bde37b80c4a3df178c20351ed87c21b3e02d86cea3d71bb406251e9818a1bb440e91a2a3cf457412c51e582fa459a404c825101219a2375c0a50dd61cca8f1c05b007a01b28f0c34506a5477e36f8748a3bb05dc07682bf22cf016c8c487c90e66095c008800522cd462602d86e30e0a46228bbd17704b91dd63fc8774a3b71924181516b802e03148b586caa3b301940fb81668f131de43c451d78f921c328eac22704911bbe37780c4a3a7469c10151d180aa473e1128248a39b04540aa429d868a0a728e5c4970a1d453e033914ea393023c14e51c790661d9e4128766a38b45fc38e46eb8f921baa8cbc09301fa465a8e1c2170a9947061698270a37f1acc409882510451b6636c87aaa29f0b4c8a751bd90661efe41287be902b205c40a46f58dea0312879c7b50faa20e23d2c8250f491cde39b90f305d546ee1348334a37311fc32846bb8d021aea8dbc1f106d546d61a08a40a3670c2c1a8834a905f20c4417913aa363066404251af88ae038a8d6c04901091b5607c86d4a2a7032c0689152a357207439b50ff809643fa8d4c80f0e5d469e38e86df901e1b7a8d2c05d018a45f40ae51a38e8a0bc23b2c8310ec9468639c918505dd1b9e40f86e6a33f455c17750b58cd21acc85a8806a33b466435d519ba276466635990b5105d465e02880aea31b023c02f8223231a0a7c396917b903e1ce28bbd17b0e5d1cae02f918c8dab024c02380ae8da71e2406286d50ded1b2639587330d921b4c36d878722ed465637880c48d9f031437686f10d921b3c36d878322ef45dc0385193901e1e0a8c8c7330f921e1a8c7c45b0a6d46361118258a31705f48aa419f8092067a380c05d01de05f406286ed0de21b2436786db0e024626036800302a9431e02590c6a30f029417586e7230b207c3a35183813211440715181a2fa03128bcd179018945fe4078700a2fb1c048bdc80f0de145e637990eb02a91d2e369874aa2ef001c1e151758126454a37ec81d0df945ce02e803d01da05dc8aac06d018a455436d470b8ff21c2a8b8d0f505d5458e8b1872aa2df07840aa408180c602028b6c81d0e5501fe031807e8e13207c384477f903a1dfa8b5c81f0ddd45868b086f4838b02540e25169822e0592381c7030ff21cc28b3c15500da459637e9163903a1b6a37cc71b103e1be2129c09704a5438604c90e0a2c3095c8afc6d30e65457639980c50da61bd2129c2db0551092e125801f04a5072604a81c8a2b7088c12b41c9823e07228acc2eb22af03143a29155903a1bb28a9c04f015d454606580cd06d5453e1128270810b018c04248038c7a1b5e36b8802a29b19ec35c90a3a1461a728a5c021006609228a4c04d2189451e2328436a28b02540e451438c2e1b12872c4ed08de16f48854231a1ca1d92117c22f046219da36cc6d91035450603e81aea27f07fc29f513d836a074a89dc67b22611d464128750a273104c21e51378d161a9289ac22b006944ce34186baa2631aac35d50e590621d3a3a9c6b321ca1d4a405c80b0cd144be2418650a25b1c443d3c8170f4d44ae34386c4a253173c893c6890d4544963e287d50ed9448e3d187bd90621ef2890c5cf0d41447e28786690f82205c405511d8f461ebe41887aea237205c3a9511986020be407151178d0a13640a884c8a22b0b6c152511385b20a9a888c3a7086d443e2098436a21b1aac35b863b105e20c43ff510b8d3a14f4247c815102e1f3a243c487019e123a884c4cf220f124c2555105803a00c41d8507b9e4a0acc83d5103844e0a92880c063020609fc03f50ff80c60a0c04250bf870e42fa87ec09908b20e1c20f50fb8326045c09f50f9a1f23a641ec8e92a1f343b474d83dd1d2143de17790f58e5643ce40e8744a1e3117c0fb852e8ee320743b850ef819e037c10d50ed87de0f5c74a43cd80d20f320cfc0630202067c04050eb8ff21c0a2cbc58d0b2e19da874c57721cf1acc3ee90e5902e209a115c229045619da871c06908b20f32870c45b083d4346031810921a1437e325865321bb0b5c86dc46301c543660f6852ea1af1a2435350d5820207a40cc821aa1a7040403190d1834a0202867c6870d4943362a484550919432e34486a4a193018c081827f0105431e0318283010542fe04c8459083114c604c8381217d14b629880df0a59431603181050105430e0f6854908aa14ca860c063020a020285fc43308a2106285ec453079942ee35783fd2173143485bc6b30f7a42d64188820a1670b7415450b1845a0a92857c6af07fa17aa856c8130fb720943ed50ab856a42a63598741100a20a2853c6750cda09a419c50a58d5e0ff428950a390224286418882ea13f13f435241c3824e070a84ed09d1b2e36c62688db0a13b135c2718d84a137126c24e8034a1331abc24b850c990b425c62984ed1909425e26b84db18ad4256235846f1add) (ReplayFast.packedGroup 6 0xad2956c02902d94aae3a98316a5530dfc85e517581fa45d2953c06503ea038a952c6310c154a8e00d8082a543156c2c0529f8c2217ea94ec70522be097a94dc2d70c8a0c0a94cc31b240d48960329224a52f0b540fc9216a4e307e493852958c5e4a4e2b085fca52314ec238528f82060202309c61301c54a3608b816ca51701641d8523383ea0194919528982ce4a1e01883cca50b012c0415283a4360ed2940c1f502cd49fe00e8080a4fb00e40e691d2a4f749941a4524f8492493c128527984b200541e1527788be498a93ac32f064e19da939c2bf0c6a182a938c2e321b549be2ad85fc8dd31bec374526d8ac216ba102d1a7040949ae22f83cca4d30c848b7526786120d22932c7651019498e1bf83cca4c300cc1d950f78faa1bdc36d878921ed497e92d86e2a4bb0fc403a50f780e2001c1e0477d857e18d487b8258873f096439687350efa1e243e4839f078a13442e1525b8e960bc292cc5fd0ab615a41285257868e42d292ac31902d9494e1158250a4a31b7c038524f8afe0a32926c6d10e9d492e1bc83c2a493045c0b251a1857a468414f5247a3521e72922d0e70ae9490e19092070e0645ba920c57f076948fe3de850ca47b03e4041443581fe10d40584737811e0ab439b523b80961bca39bc2210e6d486e1c283830ced4866036916522dd484e8cc86b6a413208c8fbc7d30a79461e15f80eb00860acc8c351f5821212228f7c11702cd47b63cb8822a3d7012c04051e782ee45ba8eec0ff015d46ce028922c86670ccc337833aa33b46441e1519b8d360d0a8b8c05f22e11cde15e8736a30f022c8c346eb81161baa8c6c08b243545de02f91e6a2e7017c8bb515b8d56467212bc0ed04ad453604891ec8da7112c3695133857e47da364c0610d9143e60ee9172853b023c14e50ed85820bc2418c09123dd20b60489208905701848ad48298d56466a413c5b521f120960349212904301a490c481f83ba477240ec44723e902a604580a8902f0b148c6480f8d6246ca405c6ab2299201635591328ffb0fc4876407180b601c2036c05b00d901ce02d807280df016c037407580b601d22f5c6ad0bd517b635685ec8bd31ab42f445e78d5a179a288c6af0a211436357850c837302340dc429f811e0a7a0ddc08d037506f604681bc878b01841e243c380c20f0a052c08b0149100e0488402878301841e043c980c20f221e3c061078d096e02f825a84bf017c12f425980be096212ec05f04b9057602e815c82af01740ab415980ba05620adc05d02b5055602e815488030244200440581221012053c08b014d02ae04580aa8ff711b421542a1811e0a82203c091080d1ade35586b686931ac41a445138d5e144a287c6af0a1d0d36358834c86971ac41a546b98d561ae23fbc81710151ece40b87b28fbb205c3ee47f1904a208239ec8250e791b3640786cc8fcf203c3f347b7901e1eda3afc80f0ebd1c9e40787268df7203c37d47d5903a47aa363c81d0d8d1e2e40e87f68ef720743c5476f8ef61dba3acc77b0eb11d0e3bd87428e2f1dec38b47d38faa1f4a3e2c7d50f891ed63ea87b48f571f543d547978faa1e5a38ac7d50e291fb640287f08f2b20143ca47df900a1f7a368c8310da11fae41887ec8ef31de43fe47c98ef21faa3d0c7790f41155e3e485568ff31f243fd47e98f921fa23b1c7c90ec51ca63e487288f731fe43dc47618ff21d8238fc7f90e3d1b2e40f86ca8efb207c3be4725903e1c92359c82d0d65208e41586b29043208c359480d90421aca403c8290d651f5e41386b28cd3203433446d1900e19a22abc7d70aad005e36880168d9b1b3400b46cb8d96005a363c6c7002d474e076805b23a548e61a281e3058e0d4a903c05f240d45be08a805d22dd470603391c0a3971abc8e546bb8d561aea889c0972225445604b9114a207025c88150bd80d242f2866c1092199106604c8418816b024c05a427180ce09c220dc09908350a9604b82a4854f025c15342a9812e0aa2858c09721610aae04b82aa82cb01940b2416b80ca05aa0b6c06502d9021e03180868163024c05840b3812602ca0b4c06502d1059e0328166838702540e141c1812a07020e3c095038d44863449120a1c70e1c8715237820a431a869c04d21a548d602380f9010148ce17191aea3a7474c036516983d201940c99168a463159c01a522f8eaa1d064028740a45b03ec057c093015d3dc603281e903320592778cef1039a072c7594ef19de2073c7b8522b8582479607982ea8e6f1cdc14f518586361cba39cd1850e7147360f1805f064647328f0c1ed0a8e086a3bbc7c90eed475e07791e48e5f0b2c02f81e323c21cbc8ad4733a3ae1cca8b3c32122cd1cbe397880f0ee53f3e18d831d1f9d1e463bc8790a203012c8805171a2b60a648b846eb857e03ac8ad82af0dd548a604580eb0566010c0525227812a07cc90b408380c6020a864c04b219148960f480e2a447118c900522182be04a290fc225049942ce04b90b2a43b0134860521b856603ac8ac46f382020202062c6f301894866085845301c542ee24b90baa42f042c90ac45501c5484e1428082a423016c8aa520f8c6e11ca906c08f2349482e3bf86da8da7016c04886d323e547de02d91f6a38b4714104520986fa47ba12bc05b031601b40028256a2ef45dc0625207858a456a902c10b22f9)) (q (ReplayFast.packedGroup 6 0x1a1c29a488991be24644ec8915275e243c48986b110461eac2668493095a04dc44453e98ec6005a4ecc9d911114e5e9aa853ea16f4c3499f49d9836a1ac448990b72395237e495892911be4ab44ec9397278713dc8655397921e22240da80c70052006c04a93970d0e1a9427e8853028202040988e2302fa3cda9cbc509271b0354068853693b3222406a80d1013200a400d8097012a24549d785210a3a19b433886a509fa4dc40a085fd13b124ae35892ad013202549e1938d067e222448c9397121e4fa448a85210a3a244c49584910cda19c433e84d1278a20343f887b52142204c26386b70d3a0eec30085b50b514fa648793e78d6206d49f2c49527c720349f0c7bd0a1d4e5e9d78915036a1ac435987590132025c1848341272e214c14c84f9042e247c0d5926f0256246c11f8316a7bf085c0d553dd8132025c94953dba1421ae29cfc099012e49bc049802d00364e7a839c35120e54f6675e83211da14f5e33493cb8f5612aa9c6d3cb27194f564c3926f13094f2e35893cb067e243c40693af0f7a24540da91cb12254f4e33585fca7a3180435c53cb89c64f143d593caa79f0bf49e6c60f0c994f2e04c8095026e12b42488495067e147448a53c98c024f1e1a786c4a78b1ac441153c3867e237a9cfc3b5087d3d5e7748f57068a4e7a9e0c7df0ea94efe11f8ecea77b3d940e68ea4a6074c0c359539f812602549cf8f56a77707447d653b9847e232a9dbc299272d3fde04c809308fe10f24eccee9053227627b4c2991dd1276606980d1135e14841b589d91ead3ba604b8ff71dd207340e78f689dd33fdc04980971d52072c77453b585323d4a803c093012e02540da80a3200e3b541568ed2a76716d42c153b1892a12b29d7c099012a4e829d6d3ad025e04dc43153ad908204cc44a53ab9e6e3a7c0e68f38a753124c26984aca23b1a140a884d30262132488e84aca74f154414c93a587fa17b29d1c7590f59401e0498097012a3b3c80282af200d4e8624c851ca73f4e6c1918f371f5a074475e539d8b1619da9cdc093012a3fd47a881d11da14e6640386d70c754e5e358926506994e5614c834d0bd21fb43b553938b722592401c803100d4e4640387df0ae13fde0498097012a3b4c7fb81d11ea54e3e3f685e893b3247c1a889d8a6f326dc1a88914a5ab112c96a52f7a5ee17a28ccd1990d7149ee40386d70c7d3fe604c8097253d3dae358927a9eaf024c04a8eeb9eae4de47b581cf1dd53d5e7ab8ff8a71b0cfc444538ba4ca0d2a9c4c48d08794e1e19f890a8db31b64256538583a2072c76f53838132024c21e5381a61a12aa9bfc6110ca14df634e881326f71f6c3f8865d0ae54ab606892ac9eaf3d5c0e88ed6a6f3072c0e68eac9deb073c77a5377a2ca05525c4cb9d17120e5c5bb53758cae198c263527b853249ea9b9c233046a19da3c0c44b06fa0f243c08406a6e3151c29a46c780be087c363536f889a0df41e4536d820e07ac071536b820e4da60f680e2a6cf0b4488153658202012c03f482f905e20429b1c5510ae94d8621284231d5d4d7e31e935d8dae2062963d2c7078105fe75b817f1d3d46f68de850ea6b7042407d8eb4a6b30afc1618f8c9dff0af415f8efea6af0ff476e53558fa6208a9a9c09705b6038a9a8c111022a3a823c1c05d0f054d3e02c8034a69b1a4433b534b819e0334361862ea3930af4175873923910a7e15e8221055a0a7a9a4c44f07854d1e00f8082a68b18dc178534383de047c0b6518183ba46040ad534185a609e418150738532180c839533f89261334256533d8926133435d84ad0f4e20d20a4c1190381050e0a4801d02854cee30186b8a67344b425653378ce2160299ac49909754cce16e9102a66319b4352532f8ae20ee63ee87ee875f0ebc01083b8a65b201c36b8640a6570e041d85329893212f2993c7a50fb615c433184aaa64b1264260532389320e9c260532185fa193298fd0a9056d4c7640387ed0bd90e0e33885830b0201641c183b0a63711fc98cc2fd0ca54c5e3f5873aa62b104c28e5313874e161a988c47f0a994c3e256930d8f56208a985c55b0bed4c2638a8822a60f1f3429e53058abe00d2981c71703a94c062af855d00694bfe232853ca5fb07c40e052fb8c3e038a97cc13703a94bde3f68806a5eb04940e052f38eca1c3a978c76d0f8a1442977c2db22054bb62ad8582a5d72034184876506994ba68df869ca5cf0c241a650618122023c9714fe188da10b27e7cfe11f9e0c8483052e588aa121407152e38aa217b2970c4950a2546de16d91b6a5bf017c3c3919322be46540068258a5bb024422687d4a5b7024c07d80e2a5b30074124435b868a0d6a96bc41d083e0e0422052d586fa0f84969c3c3241601c2968c1ed02124852967c1d101494b3601f80ef07da01c2965c5610bed4b2601f83d507864b1e905806e8163011c0584fe19f9e3f82962c11f1ee14b0e0f7811f0381070e28b81c2a58318cc30552bf8502476a95ec31d02a94ace081804d25654aee33b822b006a157412852b98afe0eca95bc3ef0d3617128d0c2ad04424682918c30301c2122a8b0c08d00be0b2c0f191608b4315a4918459b8b36168433b438b864648e21c4c38b071219da95ad16304b14a76191929d23994ace1428082a4fb076c93e52b1892a1432957c21f23c6458c12f522fa45e) (q (ReplayFast.packedGroup 6 0x5400292d29f2b1a1c3514e2d80d238b41ed83e71f2938b603480631c5e0f3c71648d180ca018c9e9433ba24e4f64468833aa7b3174c46348d18ba6173c45c846f11a14b261bc92c886770cec8654e3b830238ea19dc0db01ae0cec29a53d39e724f4c0c293d582f238829e9c0651e72018c9e3ce3b02ea389279cc18b030e05f479c53bb84be1c0c0ae51f7a3ee20e29dbc68b0d453b0603480670c2e16c2449c8931d810cee19d93b70d0e174c35153b7a73e418e45a833d10850cee27d833a9fc701a40338fd18ab216ba19dc6870d46036c064833b0b9e123219dc6870d460cec8958fe306c23f4249bc937260d3f8e34386a300d2019c03180270032418c8368e790ba63f8c45c506380d20194031802700320c847238fed0b960ed47f583d50ba622e27e8c5d311690cee34386a300ce0194361833b0ba63f4445a4fe387aa41ac2e583b49fa3019c7e8831d0642418a7e8c06700ca3f4418d8fe2a73f019c032836106654e6e10f878722be1fa412d833f0b854e561428086a6f3007c13853338be617d42d4532f857e45da8b3c17d22cd4cae3648258a56b06740b3525186f20f441e05203843e45ae1668258a28749443ce511f809a021288ec5610bfd41de16f9202a0e70e0420c50298d1e1b127ecc22f04e13d5e0f0811502b93d0e0f2811102ea4af278fc38f0ced064e0c98166902f015c1d942e98122178c111917704b2205c39a82e90ef2182a6d5c3ad00aa161a32dc67d0cb614846d54f0d85220fdc2ff4dbd900e1fb42f34b118eda1f14287465b8cfa195c33c865b0cfe2c42671c7ed0f85307696b843c9623322c1b086c50c0218846de8ce3162230740da93949daf1fac3a74b059dae27dc0998b049daf04bc09b8a769d8320f409b885e912704bc09988929c7b01940b3802901c5278e50e80a313d1276640987db0ae12676357830b036a447a4c8c5510ae125d61cb85bb0ae125ae0f59352929b19ec34e493789c216e41cc9326894f198c25385749257156c93793330bed2466209843e922b1e5c3f049138b06160402c932a920f028c46fc8070f2a10c2457c6030aa24cbc2f347fba3da1fea44bc4f92651225602980b4911313ec3524439a56a01c214bc6ab0d5a25347fc89428113022414b8949067e241a14bc089052e237c35185d3116d0ede3d784c8852f241c4468937219613dc27e89330872215a044c88901120edc14b88ef2196221c27b84fd11da213421cc49322390a5e14b92ad01a6034404b8439112e2254452829912261a94343836b115e0d4448a4913818e00a400d809709ee13f40a088410102054479e81871c79225644b80c7013200b4014801b012e49bc4ba88a30d4a13dc27e8895028221044478081076a05441cc8f43030e390221cc297255a035406884390a1206d448986a50d0e14da489c029003613dc27e81410a8e244a21cc297255a10e448c8299125625d435284f7273e25aa4bac099012e4f4a4b5d2ad012600a400d84fd028225d44c9897f12d621b4051813102a23a7a4bad2ad01a60344290836b0a8e3d5a495c099012a26bc4ce93af0a3a261c248866d223a1a9427e887488730d44495843901320254290851d134e2644248866d223a1a9427e887e92574ebc27b90cf26f110e61a78297005a00a49bc84a30d0e10e42a386a492330a5c18592ad01a6034404b83490ed21e9c48a836b0d0e1484352899309ee13f44bf886d02624ea248ad05d06423f621dbc089111224ac06a80d301a2025c48188ad076e3fdc4ee8915136a4ebc290939f06d6278c317907313ad245648188ad061606d49ee93b713ad0ede95680d301a202640498097012a25d405189150532275c93783b7136a06d475e831d0ac23b5c2ff862106d50ede4e8897501a60344049802d00364ebc290898f076e0dac4f1839d06a23c7a48ad2ad01a603440498097012a3b4c76081b5063a26d4786852106d50226495808912062224956891927ba275c4ee89c501aa031c2468097122a11bc4b2491992560224444890313b2246446d4fdb8d1a450a7d6c679278d246699089190c1e275a48cc91906163c0e1a88f6a9d8f174413849d98ba2236a4b4c7dd0ed1246630b89e2922b0c2c14c8f6b063a3f6a044c08901434ebc48a40898112225c04480a11111245606a80d10a5d028614b92ad012600b400d88df11de25ec3518955014225a4051839507623b1c1908f029227025404993d927360c849dd8f36921f0d3c7b548bd88d618ea448c8911d96108c7634891884a109c7f54297852e449a21cc02900360dd47ab8147027e13ec35481af256612ea044c0d501a2022429743bf9f5a062c71c429781a600ac2e9827081131ac49568099012a4ebc46f86a30d4a132c28e84910142022447a88e9121e0276236920881131a8c35280a101aa031c04c8093005a006c04b84890762022444a898112ce254c05184691e223c8c14c839727a9022605084cb013a1ac404488230f561f4c99f853d08da04dc448409d89960274050c0d5018e0264049802d0036173c2e5848d076a10e204ec95b0d6225b41ca9380811302244b785db1179022606a80c701260224016801b012e02541e68489076202744b085db117502761ca846920523fac83b907d1e46078408a805d052a0a5c1de83bf014202748b5490f8b9e23ea46fc0d501a2) (ReplayFast.packedGroup 6 0x551611f8bdeaa871194aa0c6010c9554fe19f8c80aa7b014405a553b892612b278fc38d1e3d54e62ea864aaa6f176c35155358d2216a2a99c23f2a0a0c5c333869b095954c6051842eaa5f0b94a96c4650ca554ae3ac8316aa53028c4118797085d549e1d88586aa4b4f0418b55238fc21f8c3ac87ab2a3f547c18b552184721622a8fc667095d5476856894caa371eac2584f779ec63ddc0e68ebaaa3315642e48582a9671144a59551788a2106aa8ac23921d1544e3ab87590f561acc32f84aeaa2313442738d2eaa1f4c34258550d826e4c3aa85cdd9099a36e2a84c39d220d541e1c384590835541635685512a07439c2b94dbd8d5a15446de52f3a5e651e2a80c43308a212ec24d8499083d53fe26d869ca9fb204c3df9098a9f71a242d954f9819e107aa7bc1b515e153d619f8b5ca9e70cfc5ad54f18d02456aa77c41f08a21102a76c1ff26a951ee04c8035027e51ea247c53f091e1a72a75c5b70b723552a74c33f1951046608c813ea24b44941a654e78f7e4c1a971c7ed25c55396010824ea9c70cf464c54e1896212ac18a84a6a9bf195c34e54dd871e107aa6dc4af29b31eac3f054d799c6144aa6ac68d0b65534e1c783810b01534618283349b63138c6d854cf8b7a1a72a66c3910b01532e2ac85cd0b5107260f781c8a99308e42c354c78cce12b2a62c1090919530e2db863ca983117431754bb8b961564a5d54bf88de4d52a5ec5cb224d52ee34485a893ff04dc09989fea90f1394a4354b989ae13b468c48278956131c1e7853c8ffb209c3fe5123892a4b8489184aaa96f01641da54b5a2361f02a59c45d0ca152c6a2b81aea95f0d0450a54ad89b6202a3f7c7f70fde17b2a55c137267d52a61cc9108a94f1eac40d894ca94b052c26454a389961a92a50c6031015527e2678d54a93b2cb409b8da2a9370cfc64e518180ba4602a4cc6ab292f1fc4409894ca92b19543f8549389c2138c6a7549190261a72a47c33f291b0d04501548b83f60dd2a44c4e109c61334699548789c2133452b5485a38e1ae298ec6ad0aa24c72975c6b125d5520e09b9302840b03b410242e9857a0ba295cc059257152060fb816c8dd7017c375545387aa514a9a2c0f726890d6e163835aa583113c960529d85964a728ebc2bf23ad1b4e07886d2a26703bc89953f388ca4fcaa02c11328094fbe1f093eea6db0b549b6537183da4dc295fc10b257d4b3e02092cea57b079495e429d858e0a72a1ec0f321d920b6225882c90570b2441551cf84ea473aa19c059287950a62229432a8230694a16540783e650a29a0c1f3282148f60209406832707a40c9507783ea41da412c1032681039e08188248153039c05442978d620a5a023c0472479070e0f981c2a1630b64858547f80a20942a3ec41d08361264a3dc381098151e6046808f25cd51de23182dd01c551d6236853ca8e71aac40354718d62201aa37c23f056d51b609993a8a8d713dc35254698d021adaa33c5d3224d4b1e1b090288de31bc4000800f258d51969e9825aa8c719cc2d7546182ee16c2a29c379007e0c84a2986db0efe45b41e180c304b9517e12e916300d951761908908a8b719d419c51cf8096473a8a7c273229d51661bc83c4a8af05ac94681b0a8ab03fc059522b855a48aa995d3d32655514e0be8072a007087c12f453388c607e436185329deb01540a34ee19dc23bd480154519e7239240ba8e3490c721ec43184d110d1513e0c48e20a89716e4a2553f387b65022413d3f3104d1ff69f98e9b0ffa3a729fdcd1f026e2bc29f9d3fb27e54cf609b933ca89b2dfca25c5bd179551261ce839916e921f643e880b10f1511e06180c104be1c0c0ad544587ba096c398873521d61e24a21c15b01820f1aa20c21f0596097a058c0f9016150fe0248117032a0502a1ec2810afe089c126543b83e60522a1cc677243650de2b28034a14719ec85186b6a86b291c19f8aa2a8670dec2118400a22708b4889543185960c6c8b9542f824e146c8a2542d8202021aa15c18b01da01b2a14c45b0a3214caa13c567082217da552caa5047e2ad2a12c053015d508e71a817d1e95508626984d909be3662a0fc04d01014e560819394a83b00841e6541b892a12aaa0cc21f265d505e40987a522114d569aa8542a82b1514a09c5090a5d504628c9144a81f07740798782a81b128c33b4ee183a2072c770540b886614c499483b0a81350241f383ed2119502683e83f32101501e0e880e9014d501602081cf0271398e2c08e618ce2130272fce5f1cc60f3c7305403879e391a9f7c3d927dd50060118019028e13e409f53ff8646207a102c177040a01b29fec5590b014fee1ef83db07c2424a9fcc22322ed4fde9e08576a7eb0b14395503180260f22350c6870d413a5e0bd81dd0411399e15782b31ccd39ee1588e7a9c3f3a5c2138e1ea05f40bc1ed9030a7e74fcc1f883f3211d4fce84583f521194fc62bf8e26a7df0f4c74553ed8aa215ca9f5c5590b0549062ee85590b0d47ee3c6872c8b630b2c8fd45ad8b6219ac2d64ffd83ba3a7a777c02700324902374c1d10dd13b6e76d8ffd039e3bba76dc1d103963b6a760c6fd02a9392e33d86b69c4b104c2fb4e198d1a3b0247fc8ff047e273270bce171c4a38540e68e229c2f385c70c81cf1c95385e0e881cb1c2d4f6611f85768dd3029c3748138a7a7)))) (q (q (ReplayFast.packedGroup 6 0x317ab51c6532d461932b5acb85178a11a45c956b38d225a8433b56b1a902069ab57c2ab2d524c2aaf3c3091ed55796af395e4ad5b0ce4b55c1230ced5aa62fe861505495a9e2ad85fd23aa160ab50c30d2d4110d60298434ad4b07dc0d756a388ae1222b50c30f00695a7e22a8488ad2b5a5452a84f11a395a5627584e314b5580633a8334a90f580463f44d9a90e1362378c0610de114ce2999694ad3b1a2cb4c569b8236047433b56718cf659c2b4cc30f06695a5e184830718854b6e0f692daad2b07dc199569388d20e54b48c4e121095a3e301910cad1b0b5c362568ba53644aa870c34f26753fae26f8a7a9fcf3fac7f384e909a634ca204c43d25ae10248705689ad12139c2758a20ad132fec2798a2294f329e427384eb14bd29e669084f314f129c627384f314e15446a888bfd09e62892a88c4db09be28826c1d5111a42136c6c156878732439a7f5cd8714fa13746924fe794c6133c5444e419fd639041ed8fe6ad0b0cf450c4dc38cf619f46e156838cf619fc65b56818cda12ea998d331097959fe11f8b46acfb15442f3567b851a47ac14456798b7616dc5c156778cfa4ba29afc60326be2532b36c39d2cd959d611f8c34a0f741ec82956738d0243cc35b56718d021a0c6464bb9a8ce2ee28dec681092e46f435b566f819e14dab36c3991a2d59ae1ce83991a19429624a84971b0d11e6240847901c5338e67190a4ab270cfcac94c93867e324ab34c67d1b75549611f952526c514462f38ce30a21576e35695daa86f158ca1b566787421302879d0f30991599627684d717f9598e333850eacbb04acb2e55f5868257d2b30c14b06650ede1db8810acbf132cb2ec3910985596e19f8b60acb3185c32692970c95595e3f8880d2a0a20043f5863d055a58eab2ac0f70c6e0b0c8cf5653867e3222b28c23f1691593e1ce83991a294f6e24b93daac9b4f049b155a7873a59329edd5a70a1d48fe91f87d88fff4f6c3ff564d8732343aabcc5b9073213a4abc564b8d02125c8de9130990758e42974a8199060cf45405649860e591e34287f6926f138449b56458b6a449ab21c46d26a959066e991cb1b8558fe301963d8d02484ab1dc5510bd1439e35690e6926f11bc49b538f900e15449c7563988c644aaad3d5a70991264625794d9132158de1fe842aac6b53642bb5633873a55e2b18c46b085558962c0805904911366b128d1909b22952541ca831a56134c52d562f8d0a1322b16c0cf0a6958ae06f8488ac531a34362514787ee451aaa1c7cd1066550ab13c45b08392a0e26784e91505589626a84ef14e1588e28086a8ac431f043d3941aaa871a04aa1561f88da11a4691561d8fd2170ab0dc6ab0d5a37c2b0cc45b0835585e19f8c72a2130e5488456158ab21612b09c6030c75584600f80330761583e32c9380ac1b15649a6560b8bae091c2c4560989c6139c2758a5aac0f157c1228586ac0b1a0c35c5603867e3142b00cca309c2317aaffc33f16a157f619f8b56abf331dc2738c56abef116c29a53898126026406380d5271152e6afc9489a91252e4afb5421abf25224af38a7d2842361aafcd5ff2bfa57e2affcd7f1b32136c68e55fd89a2139c69555fb879a16b2afccd47099e36caafbcd8709aa3492afac33f143957ce0b38332abe3018c033828cabdf0d3c1ba55ed83f657ae1728374abd3180c85155e789e2135c2768a56abcb579426f84f31a55579652d84db1505578e067852eabc311ac46f55df85964abaa77d4ef087d577621f80ff0919576e40687bd21495766492833d10f1575e1d395d58702106aae9c6031c9556de19f95b6aba313ec35454e7a9ce4262ae7c341286957363b88718ab97135c8fb8e4aab931a4413485590b9a16aa64bc33f192d571e26584c2a3771a448dd55c588ae1232ae1c5af0b56570623083ccab7f0cfc63a55bd867e326aaddc341147556e61158248ab6f0d0451e55b58732350aad9c4ed0b7a5262ab2c6af2ac956c6300863cab5f11b4051842cab5b17647ca55ab847e43a2ad4c1ff272d569e3d987c0ab4b56942db85bd1a9556966f185bb1aa5568e0ff81d2ab43198418b559f89ae13b4697557f847e55fa873d0e71321567611f8b3eab37446caccc665062d565e34885650ced565607e8650ab1719c4336958aab270d0451f5591867e2d62ac7c5d70b015636234853ca15b42b434e558b84da16caac4c3ef07d20f7483e558789b636baabfc7d722361f7418b957f0ae956161a089e8902f126440b55838abe09142c155818ab217242c0481789764ca41c08816aaff0e4409584c0a8731a44a1c557d8256132c25e557b8932016402a84c0aaf326449e5d3cb0fc155de24a9575892636b2ab9c5b51f2955c61ce9122a9fb53f434e4ec78b523b1c2d9556f873a0e64689556d826612b2ab5c54f0b01550e35b95430a7915b62b690b4aad313841cc84aaaacf04ac18b5565892a4e02ab1c39d264d558618990b4aabf08fca82555d8fd21e1aa0cd4191d4d556e09b952326c555663338316aa37546c3f05557803e4702982c5890b060eac98255558bae194a413c7d30f6a1eac3408493104d554e3488338aa43199c1c89521062d553eaa78822aaa31aac35954c7a2361e9ca638316aa9f1eaca36554d85fa1942aa5c68b2a6d552627385bb2931551e17f82f701c510be21789150ae9) (q (ReplayFast.packedGroup 6 0x200431e86010c062c6c34892cb21c3438cb824ac3aeba2acca338b1f097e4384bac828720f6519c561834f15be2c6458f8b1d0b6e19ec577975b0d3a52844058813163618043b385f90522499a870d76515654356a33833f163d41eea338b1f113e231c19f834115a65d8c4fa4ac3866643541ba44bfaeba2c645599467163e227c46386710ce619ac19f834115a627d4870976706720cd40b0835d161e5da458e82fd050e01f40ce819515de038c25f84db29662b0c36a8b0320f610fcad357698ce62c3c3358335069e16dc2b08b1b2942136c57757679566519cbb2cb1f067e09a456950e196322c7c44f88c70722438458e97638ba25d8a870c66b0ce6153c33d85b70ae21f64850856104d22c6c8708334aec70bf4329864d05120a3c22b82e1020a038cbb0c20d2ebf0d7c1ba575da7d61734559575b89b62c3abacc33f15a55d5e17e85d70c995d562e68582aea716ecba8d467163d5d3e199837521aa0a32ba6c0591e255d2e3e688330a7a18cc35b54ed8d6253b2907c0f7241d47c602d91f0ae9309d4b9ec22504e150fe1909206a42b111c2629250a03b041403181f924293f8e04b82d901c5276e225837d078108d615482a5046a17da4e6c11f2681268608285452d3d26569618e531eaa408480e84b9287d24460c181771e7d24262ad85f891ff1844326433b8676242446b89110676242446b806700c6006401288ff050e0a344b1c5cd04a123fe19d890913b6265446b88ff0b9a3f8a47fc33b1212235c00c82e5118e019c0318025139a23fc128828b0b6a4dec400864108de258a488c06700c6006401289a092135cf419d8911118e0cfc48449218c2217e2484c67d00ce018c00c8025273e22d448490e51242268617e8287051a175c128491193420cfc488574789f6433a492d73d273e213c492833d067621e2492c33b124924469cf8910ae8b03bc0385743867a2492ba0c44f043e4672b9fc3f70bed5cf606d80d70a6952b603380650665213e19f8341109d469e184834aa0bf0c7482f49c7a34e01ba4e0c3d5210d265606d80d70d1a14d24acc7670691245e09b84b0918f265446389c100d2019c032973d122e1a44199973b069e5b0c2d9939f0b6a18044e394ad12b15cf6463833f13815cee03380652e7319cc3358338ae6f008c00c8146918f519c46346d98db21a72b9ac7a5220d5cce7308586ae6307e41b5534585864d121adc1e306b5475e19091d6a59f03a49674ced8d5633b2680c6ab1a01064e08b8192a88b1a2c84f5179898a51128b8c05d22f10a6e14d91708dd30104374572f86365102b96c2c10dea1d2c876572ba6de464412e519da33a45aab94c3e7007e01bab93c00504b15c9623f860f08355c8e0259134923b2474a338b5a828344140a0491d99620d0448e52fb8d1a18b436251b5892e06d4287491d98b62904b8c8cb125f63224b9284f918f6136c33e91b5123e2474b919727195e0d941b194cf08f2204c63587a522115c9652091b525f6247c48e97270a4a5c92b93c68d0d8a0dd43168527242d5c961b2970f020a52c2b91c47d090a5c3c7ed571b8c2e3f6c2e492970c995c5eb2c8fdaa5f729048da891f123a5c5c644971b0a9a1484293852509f213f464a8c7b1962316c24b867d25f6204ca678caf2e434464328571f8256069ab8ec05707615c6e8da84cb0a995c5eb8b8cb12e331a1c84f5717a36a1534644867d099613e463d8c5b09264bec40994cf0c2e32ba97dc7a50f7e148464a941b0a1a0e441ca83f7086e31aa084c109235d46d68da854725f61a92b8ac4f909794bee34391b59962085c8da461d8c3a4beab89c495026212b4896913cae230b5c9b5570f86ca0d8c071570d89f2085c2a684550a4e05b40d7914900fa038c1b1956b85ea0dd2189c7d70f4e12b49c08313072255ac85a482f905e2532b85c34114155c2606680cf0c5d5c1e06e80df0c5d5c162fc90b10b655c0eb6b8302ae03024c04c843eadff025404c851cadfb020414756fb81a214d2b7cc15f06715bde336866f02515bd61d38580ac170eacb0556f38d2209a4ae156f18aba0e942c056ef9b8a356c2678da6addb3c4c28e56eb830605c471f56e9875a582ab73c33304e6160cb72c6730cd60cda4aac4df09e62552b71c5a30ced5b8624a84ae9e33156c4898f18ad871a442d755f980fa0a32a43d5f9290d588624c849d22894ac6b1092b0ad7b0a64975552785320ad276bced70bd11be637c8138a0df0e9c2204d018d621ab46804ced8d5e1ac46765049874a126c26050478c1e17e2820d0b12db53c66b5e95269df33be482382af207d3c4e04c96c29df73bec8378f190562412277dcefb055a0acc7894efb9df60abc82056df88aa14d2b6ec66d2b855b6e87185acadb30b4415456d785a20b5c2fc56d58ab6546430793670bf15b4e16882a4ada30a641a4562b819658aab67c1ef02cd5a9e2ad85832d4e5b3602c8580ad9717249e656c9844e0aaa114c67304525892a11d423030e05d472456c7853242aab62c1f122894b6601792d8ad870e0401a5527a616156cb54801f0066549ab60c15700161f52b5fc34114350e361c68418ad6f048c0b6528186724a0419a55f9abf213b4b5b566f819659baafbd5f70a395af62ad930b0bfa089cb5456bb882e4c2ab5cd6190a3955d685295751b215ade6288c5709c6) (ReplayFast.packedGroup 6 0x4447e64acf8586022c030844f231a1bac81c46f99fae04447c646eb8586455c9a242e984420ab48e44111822205c2119c0310765044e01980311f6100260fd8435020a153427c804d01f212e425984f70206032c066853906ea3d1c00481130d862b3c1b5830f0251044e328811303ba05e49a882091d8a1c843a5823305d23aac75a93451d750ba60e586ea84673b7c76a93451dc5044e7658ebd1d3e3b0c76681cb030a18dc4fd4009894a013421a810501f2040c0fd854d24ee12cc25c84f91e8e0dd427b80cf01960334031853902260c641b585210d821b0c328800904660a94784907305d2303c0e880410df2061410546f98e3a1bec19e813885d301740ee81710df2022c0fd81cd1eee3d547af8f5308923d32119c1fb0a72129410e822f04564dcc11981dd02e23c2483986f9039a3ddc7a88f551ebe3d4c809844905d13c2621e8f0908111be60bc86eb867e27f20b8c1dd02e2074402086f9041108ce0458f3703a201047b181db040e1c7437d81850271002604581fb06ea043c0088fb3045e08ac00441138116013421a810501f2040c0fd854d24ee12cc25c84f91e8e0dd40318233021e00445678fb30dd642c4113800980123cdc0898f63862a3eba004c00901163d8a7d9c0c728f600d428e966f0d820d847d8c31124351bae004810f0116040c08280c700c600cc7d886c12e4608bc3758f6383ba044408a8f551ebe3d8c7a78449056659527d8c0cb019a0dac7c5c30d2b2d1bae008800301163cdc0e881131f663ed43758fb0959f032c06680c7009a018c361966f06d614741c08f132d42565a119c04d086a041407c810303f6153425984b91e8e0dd406580cd018e018c567838104661b0c7c54233886a041407c810303f6153425984b9009a13e47a38acf06ea033c06580cd018e018c7e1911504664dcc360959706d53cde7a48f451e7e3cdc79d844726b2076c8bb4fc387023c2496b85211f170dacb50812928713d3615796549e1317e43398569025251ea567c1fb06ea033429c843d0a3a59bc36183610ca208d42fd891d1e12303c0e88ad1159642ec5674f4783f60dd406580cd038a07042908519006204941b58f3d887a58341d94ec583ba3b12607cf491e8e3cfc79e8f4d084a18dc1578c0e9e1307740bc8ec5a38a055221ac1fb283e10d4961943b2ec93afe15e82f0886b07eca0f816f1f9e13e42a6914908aa018c29c8fd304f20a1417e82f504fe3c242458435063210841d08f8b01120654b8680e303b2082438d86e71d8a3afc7e1901106363ec27e1c31b1f853afe18d8ebe9d8b3edc7628fc52023073402180a69fa7452403183751fa607e482e970d06ba12740b681aa9e1307eca0f816f1f9e13e42a6914908aa018c29c828505fa3c2424582090742077c0ed8f8b032a5c347db4fd3a2921154031837503f24174b86901d093206ac95683610a6d3c2638e91a903f6507c27c854d229211540268063050a0bf413f848b086a10841d08f091f16065409d970d0666022401a821d04b53e2e27c84bd0cda19c4ae14f098e361b9c38e875f02de3c248cd8fd52076065418a8f8a9e133f4c7848195247a3e227e7c1fb283e052c27c854d22925d940ee845500c614e4104871d0e3645fc8d48fcf22de056c0aa80112e1a0dd413c82fd05ea122c91383a1217a096c80884c520295c3625b81f9029241760fc845520ba10ccb86505d83f2115482e970d8a3a14dcb8790678d86417e9638088a0bb115424580990a6249c482f4fcfa83e052c27c854d22925d9409d84b708aa018c18c8fcf06ea07e4044943b2e1a49c482e84330a62122c82fd757102d417628e8536a0270c848094fcf86321e340a5914908aa018c13c82fd05ea122c21083a108660224b86901d01c63f3c85e905f06fa112c20185df2db25c1c190831d20ba178c833505f8642417abb2c4f903555d8e7b8975d803a46c2badc22d05b209c2b67c11f2d9d05a60b58169019649fabacc10b04f2020abaad2030e6a1f242e0539ba7360f0aba9d2df07865d46007801522ed4a461eb9290ae9f0e04b0c571f889214f2b54c5592ea952ce0fa816aa94f185c2d450d5888a11ca83dc05904a13c661368248961f18642d54afb89261344a5384ac95bf16dc4fad37d0cae1954a81438f8ce214741c79618906b116c20c475184d20cca25fc4bf15662b7c41a8b1d0ea25d42463c5812d5210cc78c475185fa08e444f88c7067e0d0456989f52ec21d442e88653161e19323a8c8c7113e0c2433d875116320bf4bb0834f06ba174417e889f118e194c32684570c02038c35c848310662bbc57d87db2ea60e5c2bb475185fa5d842eb97570ca6180422b8b0f069e0d7435c810901c620cc0828751051a0c5c195971e961f0dd408482652e9d20d655986ab20f62c7c33d833f15a64354a598835163209141239759069e09a458f834113ea0cfc569889f118e0ccc0af8b0f006a5bc458194b90627124c18957598cf6569e3559198906b08e486a94b315de16dc41a54b38c02180c58d82690d2252862b085aaa1ab08e42da82770b9a1a4458c8aef106a18043018b1b106f158496590e30b6520d633d86b7106620d441b87db102a1b5c2bb869d07c618ea83dd46715652b0e3ef9470897f2acca338b1f2eba2c6425f907b163a16dc56182e521aa2b4c58e86ab0fe2))) (q (ReplayFast.packedGroup 6 0x45c3dc81dd02f20824567871d204645fc95e4acf83ba073407482090e3a45fc0ab84c5257a40920b8c1fb03a207340748009013614e476a8171159e388c7758ee38072077c1048e5d8e3a1b7c0364acf91ca271e0e184bc91cb151407c48b18ac217e23ddc7bb07be0f7472e47bb9cb60f8481647b99c723eec1ef8fb881531c7c104409f959e12e402b80e9001214e4a1d80a9013d13d60fb836106ba22c495340a9839a05bc09f81171dbe271a04fc09f0d2603a400481cd03f62b3c25c943b01f2115429c84f51df21b7437086e70e3e08240ec81df03ba1eec3dc8fb706ea1a6c032810b22fa409c80b8649091610841d380a90bba0ac414090088f7312e4a1d8455096e015c3dc813b035e01949468361064e0cbc1ae85371162486c33b8479006a15a41c747bb839a3c1a3dcc85b1dc6216423c833f06ba28ca27ac09f01d200240e681fb159e12e4a1d80f908aa12dc02b85391cb613d41a781df04121c748c9837502161a6c72e864909160e8421990bd1cb2395c1be844b07851ede1a7948a89eb39541b68e531e12288447288e7067e04ec0d78bd9166e0cac193832f25760a1a04fc0e90012073456784b9287614e4252809f02de3c1c27a87bb0f6e1ee43a5871d0dc2082405f81df1df239541b68e5305d63c2615782b31ca24bbc7264f0781d2396c01c806f0dc21b8c38f874b041202fc0ef902506da4084780c2eb055e0acc80d92ef20193be601c806e813f12e402b81cd01d204fc0178117138e027c76fc18d02f638e204fc4a51dc6288427a83a7013e1ee483d8a5d0dc208fc0378e4c938f03a472d8fbb007207740bb89c704112b3e07c81d1039a03a400481fb1daa3b7c25e84cb09ee3be423f83a7159e3c040b88a2114ba3c1611f8ade9e0305c45304ef983a2073477c4eff8196037c2454ef982e23b8e52980a314413b7e0fd80e900123b540e881cd013614e4259849d0386388c7b08039031a01bc370871f1d2e08249d581d902cd3b5627c81b09d9b0ff47ae4ec388a25752607cd572c7e356a07cc0e9001207ec2a684f7097213e407c81d124ee073404d8c0f0e8e07cc0e28519087a05c45368ebd814628b2714c3db1e89303e0e881cd159f05c45314233803a08ca3a3cf5b1ebe0f6c71143bf86160d2a07cc0e924ee0cfc07c417183161ba4b678e2282d30a9471440f982d2026c0fd854d097213e404580090a7203e40e681d102e20db41df96cf1dd6388c0ef80392856062c8ff43bf8dd20efc0ee8ec50412043c009871d23261d1c488c1f303811d1e7ad8f5f103a388a1dfc6e91c423d147a48f4107b6111c0ef9431140e28cc1348f3a82e33d540f996cf038205c479f810f1d8903e60b481fb0a9a13e427b80f9077d08c60fb816a81f3026c0fd854d097213e425984f700121d1c07c8231061a0c3c4888995830a1ba2488c84113ca1be4134833306da0a1a118c691066e0ce41b6826902e2279207cc1f723b200a400e8031024203e41b6823112220bec4f28341157124469008691066908c622d8f3c81f307dc086837506ba03e422d8e3c82e32444b758e2a82d305a417281fb0a9a12e427c84f700120dd41a78171077e07340e886e9143a28c41598309062e08c41a546e983f63ce49ea43bfab0a2b620b8c1fb05ca0dd40fc8009013604342a684b909f212cc29c835d06c21ba445883bf03b607343a3927101c6265422d823502e20164a1c4171840e1c6c373922905ca026c2528171065a486c33b822f006a00dc05282af1df2399c2c7904325aa40f24cac4a5064a0c3437c81708e8f234441e43bf83f61534172837503f20d84458809b097212cc004810d06ba1ba40e083bf064a0c3488a874700b2493a458c0d5275e14da1dfc1fb11620b941ba835d03f2002404d810d077e038a458c0672aa50efe0fd82e506ea07e404d854d097212cc004810d06ba1ba40e084f90886116c2318235077e4d3237cc059006a0e9483d43bf811607ec3358339045e1be475e82bd055e09a44588b3d140245640a783be8dd300a4011830f01c604a428f81c482d307ec004809b05ca04342a684b909f20194b6781f723b205ac0178029024205a421a95ed24e20d7419780e32d5a116c37c82350e8d10d6195837482d307ec2a684f903ee05ac8ec810f0052002404d810d096614e40ed81cd040e1c6c38481bb0a1205a4032927106e905a60fb92c70a6e116c07cc1210062007479e400983f60e4429c84a500d6013421a80cb020a03e4081854d24ee132c25c84f9010a0024b67816902ce0c64187802f0062043c1ba8361065e0cac88a966f2d5a142437c82890af20ecc210858b0dd22b3c60789950e8f3af415e8746981f076c6078ebda00a0c547a94c0f83b602fc3a3c2af05d61d243a391a90dce4fd49678f50959f3bfc6078acf03b63b3c18a8ea0981f023c0468ed2959f2b3c7858f331e56111c8b94acf959e45cc7838f0500c21baa567c449089e3ca2374c6e91daa3c5c78e8f01011a076c22782cd22e51ba637481db132b073410381bb0e121c6a374c995030a1ba237cc57d20f505c637c805f057e05c46078acf1f41303e0e88111230e3f2a567cfa91f0a111c8c64171857e017c0458acf089e4cbc375918d00223f240b88f80959f0afc02f8acf03a204448c38fc6959f3dfc7ce844923191be637c8acf1f0e) (q (ReplayFast.packedGroup 6 0x12ea3a3c35106160d22391c561208d1c8630792ca8e370c6c37346fb812e0b7408446e983a2072c76846e785960972366c25d23225162363c66d2c0113d6227932a88eb132c2da869b0d522e4a1fdc2dd054d0fe6134828885d30e5c2b842e78bb61aa214ac5b721cd08c60fb82310a6e0d7481442938526073c0e58eec85273b640e88ffa837306e4758418383063a9a105d26d0c5d081e08290bd005a0084071808306ba55aa102ceb71ec207347ba41b99ede07347ad41839ea207347b341399d5e3a9c758844f043e0de41e8919c8237274411f890281d3178c4af404381c600ac1384041807a01ba004c0e90012010425c811b013e010a052c2e30c5d027e0bc818b031e3922021c1fb01d2002404f8041023614e4105871d0e361b9c09c8183037212e42a684550e321b7ca1d8043014a015c0958205035e04fc4f589e7005e0c24149831724b21c9c3a789f90eca0a64973927d040d0a4e04d8efb052639a41ef904485270abc73383df2079081e73f8e7d07ba3a02102c1fb01d2002404f8041023614e4105871d0e361b9c09c8183037212e42a684550e321b7ca1d8043014a015c0d78375027e05c60179114814f00bc09f40a589721534085845502560e440b8848b074e06bc4f589fb13ee0c2418b85b927ed010e02180a708420294085848b02e30bf40d789e4814b010c914808b040a05c40528e531d0a3a0c858811506fa1b1c73942059fbe38fc1ef8fdc837700b41d941b983f6010425c92a90a99060e074811b03f6010425c8009035e027c4f64139813e07ec02084b90a9a12dc02b8099086614c41c08ec30a4614840c1883d076606e4337813f005e04e41ba911512120b8cb06836a8273156c09c41b98ab60636b4d813e830707ec02084b901d2046c00481ae82e3010c03641698c4a0a8c2fc411b83f6010425c854d096e015c04f80e90012019408b81f70236026421983811e263b0c2b4928d2d4219dc197837502735b5c90b411b83ee12dc08d81490a39046e25c854d03ee045c032846500ae046c1ba82e5027e05a409c860105ae485c44d88a70d5e49ea09cc1f708aa04e4a58416983ee019422a91190c8e022409cd0290a6d046e25c854d03ee045c22a8057027e046c09c835d2519029602192291cf6029209cc1f700ca153422a80e329620d84b37411b818e13d4044411183ee03e60b7816681574dcc1524041815606140748009013e02ac02084a50a72044407c81fb1daa082c38e871b0df61b9c09c9405014e043c08d854523b2391c71c84252682391208dc54d138e046c71c40f98a7203a40558041013e060c72e820a815707ec07480091daa027c07c8171015649dc01c81690316474a0b4c1db03ba1d1cb678e291e9102ae0748009013e07ec76a80f902e214e4055818d1c4102ae71992771c5e0f6471b844700c203a404596cf23b21d1c017801d0062043c0ed82070e361c6438486e70faa06e40b480ab014a108402193f1076505a615d829502d106360748009013e07ec76a80f90a9a13dc0b892771c5e38cc1ec8e37088e0184045853903ba081c38d87190e461b9c3ea87a1031a06ec4f78475014e02ac1d3863100860b9c2ee8e27050238aa0ddc841107a38cc210842508d638c44fd838108b65864839860f0a465c820c6c14b0dd105c629c89ed031638cc37492771c5e111c07496cf23b2388c08781db040e1c6c39187090f4206ec238850908421094718845b20e503e60748009013e07ec76a80f902e2062c4f641718a8a046c71a8e2102f627b207cc171255207ec07480091daa027c045853901f2076c103871d0e361c6437382051c5e00e405380a50842016c0ed854508aa046c25e93291f3e3d141c6818d022a3e6c4f983fb07f21b343ea821d05260aec1528f8e840b03a404f800903f63b54102854502360ba2102c0e9001203e40ed80e9013e14e401c83df001207ec76a8545023608147a542e99c6a38840bd84c513e10a6e1ef83e11f55046e2a281f7097a12740b340f9a552388c7ad83df0a8a3d8204fc1cd03a203e404f811b25520a6c47289c71ec20f7c7ad429b81f2046c0748009039a074471181718a8a271a08dc09f01d200240e6817103f612e41b684b700ae0d3c1c885392876046c0329277022e04fc0b787211cb6394c72b8f090f760f743dc86a5159e394414d8f131cb21c9c1748e4c8e4f15fc83d42e9857a0bac3a4872700861cdc11082e9048617948d389690ae10a6e729822f0456393c1438e4d0e6e0ba45a3833f05352b3e9b991148f7307e419794b08e43073407480390e420f7c80f806d0dc21b8c38f874b041202fc17582af05664064977900a8e4300e40e680e9204201b437086e30e3e1d2c10480bf1e01046ea1d8057039a03a40fd81af159e04fc017811b222a1c8401c87b92042406c15782bd00da39568ef82ea8f732b3c1fa8e550f72165c7de4e55807203a472e8e968e4303a471c8e5b1ca6394474b8f09057a1c843a582ea959f3b7c72d81771f7505c604f80f901d200240fd837502e250ec22a84b70972015c08581cd01d207ec29c92a9159e04fc0b781af00ca07dca2b917d0632511477187bb0c92122c1d384330bba147413d85370d6a3be472a83df20493be60ef8ef92b9a082277cc35905960b1c8074ee381d2395c7719022959f50ec0e680e9021e) (ReplayFast.packedGroup 6 0xa5e2f2888d1e8207ec9d7889b110e246c48f88f5052e4e5a47ac981133225b444f88f5092604dc99c885c923721347a088c51e6e246c10b89d30d5a4ebc4c489bf09c6267c249950d114d246e7a093af1236247c44d88c51e6e07ec4c98987130224cc4b349939e6e07ec4c989bd12da1ab441188f50e2a217444f49939e6e07ec9cb897f8d621ab44a149338d5a590a48fc91f09a2138c4cc491f92f6135c4c0491b9136231479b80d501a6026404a85b50a4218bc28e838f0cda035401683cd0b5123164628f410b7616f44e548c59e8225842db895c914b0cfc48d489b9136026404990cd0879226e04a80990a3a024c01685b51fee3e1c21e90bd0ce219b4a53488d8bca21dc0fd888d1f1e0a5c9cb89aa911b1794443c217109921de7b48f4090bb028c09b81d68bcb179444d8ee910ba21dc79b8f5b11e121762f285b510ba220e4dd88c490bb179444d885d1dd23d0479b89af0d5a178c3f888831066392c4db4883909a3d0444188871326136c4ab48878126025444d80d501a2081427c852e9107024c04a889b10ba3ba479b89af0bc625fc09b86171eed17962f288831e6e15ac48f88a5110e22341848f6b069e0dd417e8f44923f024c04a93af0b6a3ba47c78205123e1ab441187d70f56446c49981372a1e5484256493391da0a64499491f9e8216d479b856b01a20cfc76e891f05fa0dd43298361130b1514b6f48838bca16d44c289bb110526169d785e50b6a261409b88c11377006c01582fd04a20fe404449858bca261477889bb13913bc67a080970b761c8c4af49bb9e9619c4b7f4985a75e3d044dd89850b76254a4ddc6ad10461f5c3d5911b1146266ca9988ee9147124c26884ac8bcb4ebc04980951e82035406985e527ba3bc47d085b71146272409b8ee910ba1ab42f188231eee1eac317852113764cfc4cd4fa18126025406a80d313a63e8445345e5a75e024c04a80d501a63cdc2f289d3114e26247d0c6ad1dd2217409b85e31eee18bc29089bf216e267a2f2cf410b7a24bc7a085bd111e0c2477486b11e8216f479b85e50532257a2f2c85d1dd24ebc7a088f911da179434b90b5092623ba7b4c9b10b7a255a7a2c88311663da476e4ed391f63d14769896e9ebb125409884ac9de33d044c485b713093b8614c8ed38132024c04b809501463c3c76983fd036a250a102cee1040921367d0884c9dbb233479b88ca90bb026404980951de221747ff81d11db9217604c8093012a3bc47ae484d90ba3d047d985bd1f52006c014813f111e3cdc774834110ea215c14c884c9f1f1a6c7a04ecd874e5c024d6c2392d5121767a08fa11f6221747c78f410b6a16dc2de89ad10e60d047a049ad90b6255c2ac858107220e9c4a984eb2ac921de7a089b10b6e26b242ecf8f1e820264014801b012a04fc7da8f3710ee0d04420885710da217443a81b51d9921de7d08f4110ee16f442d812f111d21de43b812f114d3ed67d08fa99e823ec47a085b71f513ece7a08fb1868221da7d7c6af0d6224ea7d0cfa11f36006c01582511e8216d47d788bb0b76232a7d7c0c700365bf27d0cf4105fa3e827d4c34110e53e861a088469f3716d4044802d003600ac2ac95192de609227c7c0d1012a026428e86750cda00a40b3808906de0cda7c6cfdb0c2e0db43264f8781aa5bea7bdc2b1055e3dea7a0cf411f0b035401683cc9f03026404b911c9eff19bc33985a89ecf09a41464431814610c27b2c5b507c250227b1d3bd1e9d3b967728ff3039e3d927b0c0d501a24ebc27b852e9eb724ec14c89ae9dcf073c7734f4181123d042da85592d8609a49db88da9db7546400d802b049106e676d81b89eab19bca314f539d4a15bc7574f51818e4a8a7a5c099012e17f27a0cf511e823d2c06980d1013202542da851d0cda19c42d7836b04d21a8c46d4f519e824e327a5d6451e953d368c983c29e9716d4044869111b63d1e13485af0ce60cd27a0c5b51f2a27447a389291e824b1a7a3c31901113d1647d89d30532251271fc68d0ac238fa7a0c61727262772350c0d501a61a84890862e9e7f00cc01883109cc30e9c73093129e7b00c424f8f3b9222147279bc097013249ba799c4cb219d3cae1908ec49e532a4c2368a6c9e3b10342fb4f1788c24892785c51921b13c26ace8bbe922b10c448a8576964312fc5904f079a3a3c0609b8aee9df31b6c0364eed826e2bda771cb1f026e366276fd50b1b39364e2738d929db33504a498d1e9b2713b46c94ed18b72298a74bc23f15313a160998b0885ef0bdc132828c9d07388c3254e8189ce2de273fc4eb150939f630d81089cf7186c32646eb81ee1baa288c51107fa42bc33194d68a230ff42884e73861239a614c834c9ccf1a0c35583512331397671192c69cb7158472cc6210bf1395e235932c9cab0ccc729d69923b139462d98e51064a19da728c2df1fb1393eb4d80349c9b0cd419c81f52d5a059a724c499097a3916a1d851c9c6f4c9ca48422f845e38da71fc6210b5138e600f92609c6f0b7c19282709c63013c05a4e2f8b9e3e52715c621258d38a61d384ba9c4f185c2e4971b0c95388e23197109c43118c22d92ca93f31a3431085aa93df5a84a1c49eb81de18e475f49c79caa478a4b4d76106c240a41ba82130c39239633e910a907b1a0487991308f7712542a8839d0ae20ff491f47b980ae))))) (q (q (q (ReplayFast.packedGroup 6 0x405e08081e90332059c00e90c100fe3ad477882851d5540560f481992eba059a805c46320263a7c0f4900aa027131475b81a521a6151c86c93250a01402e080819902ce5b3c0b58e3d003a3a8418c82d705c60b7417090c11d563ab47548ea71d6a03dc11191609faf0de47fd8447201615bc75586391fad4046080806326d1403607880709faf3f5c1e1500b802a3adc8698eaf06f206942da8ffb088e44047528f5327363a9c13c96150786284c3c383412c391cae00a8eb721a63abc1bc81a51d763d143198eab22023f6200ac0151d5e0de48054015852e402c007801506fa3acc806872b08ba04047fd8063088e0f1c2628e9f03d20664b678e3d1c4649c475082e11d563ab40f18ea701ee4cba806c04d0b6a3fec22383bb1d763d14755900d078e131474f91b1201f09e42d6500b9ff6402c75d9349201b18cc3c387e9256d402e7fd844707861cae14b810100c61e1c8af84630e5540261b88eaca00b03dc31c84768e5707b407182bb05ba0b84754872b1d4d3ffe7a28eb91de250427fdc3db07ae0f3c70a8f399d6e434c7574ef19de23ce470a4ff38be6444a7efc2ad05dd3f769bc80829fb33abc7a983d326923f5eaae85c09fa709e4aab80829f9f058419b4fcd82f245ba7e5c31906be0dc4751942f03ba05e49a8815486f70dec4998eae9da7023c9fc451780b207640ef81dd03b63ab474f8ea108aa15140328095023e14d429793430d82145c193822b1da53be612e917322da000477c4fc78c0209541dd92370b593f0e7e18fc71f931d249a24fc7889e464c8d483c31f8b00548b54fc39e8a3ae47e08e150506012c16683d7010a3adc0ce8e9f06424d1487a825c9f8303dc1668fbd87b613d27ddceaf1d8710cc7614fb983f21154031810526a60b8c361927101320a5c75c864325293ede22584471d663ad404c901c9f6b10cc7574fb19f623aa49fa87350ef2182c2ef85e31d66146487e4fb188be07e4031935302023a8c0ee92c31d3d3e8e05b93f50e6a1de477485e31f463aca796c21d04463aa416d82a69dd318d414b82bf24e6112475a8ee9000a088c75482db203a3cb470a4ee98c6a0afc77482589f473e8c7d4c38721793e8e31a80c103b20afc75a8f451d6201a422c83871f523ec47568fa326a63aa49fa87350f421de47d9d20f0c1610842ef841a9f63078c28c8ea09f530e1c22c8635217e107c21085df08e649cc3fc879e9f473ad47a28eb1070e01a430082e50b6a193c31a80c103b20a5c15f82550a323a840ed81e11d463a7c28a8fa302ce05ac00e83192d6609742b08735071e1e84210920e9f4704040cd8215051a435c75b9329213a2f4a376ceb5057e10e437684471f43438c75844398002003421c4f7783da117c03485a50b263a9c75c82bf052e3ddc96880e31d6a040470a83f31f1e3e6e8718eb29f1f024422286ec9f0f475c74f4f778b263ae42d28ea705c60b7430d8ead1d524fd48d48749219a3ad431c90ec939b27347504f6986de3ab40f181e51d42273474f4f5b9d5a0dbc7514f4ba1623aa27a2d34507b20b0c22387490e8a1d348c9878b0f424d24960920f06ee0df42ef84212c323aca7a0ceab058618dc07b83db24b61e1c3719349000e01c279cc2c301ee0f6c27a8ea70c6e09dc752803d1e5b497c0384ef1858618dc07b827d05063a9c75292031dd346a43a482f09dbb07d40b581b303ea019476e8e15033a3adc1eb83d107ba3ad47578eb9020a452422a935304fa3aa49fa8ea69dbb07d41ef83d507b60f8475b8eaf1d6a3ae422a8545290214d4297801d0062048409186c10cee15e41d984330a393b4e90d80349ccb0a5c31986351d6a3aac16a88209c770de422783c899d3444c71f90768b2316449ce4149829212f217fc2ff0ca604141474ccd999a3a341ed9084999b0f3c1ea8e98937b1ab44de4ac1ad2a582427984ed14e9274e4e98e6502fa3f024e9c1911c7527264ff8a7e937f26fc0978133158126fe511813713cd26f635786b119d126ee9b08f98936f26bc7d184271d6926be21484231d652656078914312c1264e0f48166931342f40109758930f0774262815a9303111c29d83d708ed259e02b814692c3108c86a493b941604dc4f24933809a020a48dc60f294108a6114824a91eb2f8c11f8c9c918b1aac3588ccc914b34b49fd933e91373ce44ca93c6911b0f6c1e78e8e910f0f9484548838c1e192a43bc4f70d5117a61b988d08bcb151435442978bca3e6c14b450b842e0dd214bcf410bd216ec47382970bca3d042f486af0132006c04b802b012a08fc12888770e4623342a888b706120a6481f90050a161a5c85a4877803600ac12885e91e8216ec2f285b505fa0fe49c345e9919617947a0801b005616d417e825107f222922f2c8c51e6e3d042f289d30b7a257a2f2c5e912c217944c482971e8216d427395650ab253322f4cf410b7a21dc49785b51e8216f49f58239052e1abc14c880d100e1d943f587412a4e18d42f48665069a06d444748779e8216f4473484d836a39ca2f2c5e510ee3cdc4af82971d9a25441fe88e70d5e201c3ca888f109a3d0404c8093014656bc4ad869b09f23cb243bc9610bcb3b3479b82971e8216f476988a6852f00a400d8297028e16d49d785e511064ebc14b812b0bca3cdc4d786ad2a3208e43a98317061224ea2f2d3af10ed) (q (ReplayFast.packedGroup 6 0x455e0858eb5019e00f42cc8eb907e6403411c86db0dc645b43f491431d4e16942cc8ebb1d720fcc31985c124c63d4a8a1c221058a0962890c16f02ee059474f511d8efe16947588595078e0f8475c510da2ce3a9a885c79d0f3245fcb60510180c6040c0714fcd86320cac7e68e9ea1ff0f6c1ef8eb521e7151475b50d7811a40e286ac0e500e940ee0358107034e095c0b7810b1d6a0394067877b24c63ac48f983db207542de2bf921e8ef7042c75a80e5019e032c75793612e520f9c36d86e50ef61e84a1484710a1214e429750af83be0b043ea50779d5607ec035810d036205bc072942b23c600dc0028ea50a2e15fc9978ea7044a09dc127505d87c20f0c81dd20b00e91dce1958ead05c20ca4198825702be058403283190132117407180e50ee63adc0cd8ea320763fce7f98ea8a077077c04782c7018a1dd491c903983823a82818c5f3054d406e04782c723291dce072809902de406c370876123361bee2ca8eb884af0584032816f0632110c8168e1504ae3adc81d86fb1d62112c22790391d663aec753809905c2038a37dc065205a095c0d8905d1d6a3adc70a80bb02c205bc18c86fb1d76113475980990ee64b441378ea68df71bec2d285931d523a9c75c920707ea40c282ec0bb0182111c22284491d623acc75d80991c463ddc7554257a05a385405d80c3088605bc18c82571d6a111c2248eb11d76498c75785a52e523a9c823c6db22da097212bd02d1c2a02ec061844302c205bc81f8eb10896113c7598ebb0a8a095c29a852f1d4e1a3c28a83290b3a19da81fc31924c60f347578691071200fc194945f1d4d40b60ce902c8ee73e8412bc06b0182030c221846502be05840b78319207e3ab48238ea30362151429a86b506b21dcc36f91a904ad411e032902526b640e475b5045857e0b1475592051d5140fe0b080650886112c2278eb31d76026436192710a6a151481d502d833240fc75a902d1d5a0c9c19790451d62113c7db82e31d7541161c490bca07740ec0d881051d6a40fe2238445207b3e6c758503b817603049ad8107088e11247558eb11eee3aea816d02d020a06c2816d02d036140e605d80c308860f7c225844f1d663aec04c80e305ba3aa4111825f2063458c03a502d82be058403283190886081c758844b089e3acc75d809901c60b8416e8ea71d521cbc813d3411d4140960cd91d8a03f486c9a7501b80ce478c0368ea5006e089401f803524363aba7a6c1a5020247820e4c061088a024407a81c9079e0f5c7578eb725663aac4d7878f0faa1bbc38c87450f1a406c80c846f05e11e3e0ec81dd03b63a7c750819d023e059a0e4c0f506fa0184222809100c63d3475589af203e1e3c3ce919503be07740ed8ead1d3e3a8408f81c91302408675b819d23b1072604a84450c6218dc75d92712696177c203850903913d3607a837d088a4acc9b093952042077474f819d1d6e4a447a6879ca0470cac7535021a5663abc081828501ea0df4030844501220f0c8c9879d232a258415d86310605407e222837d1e99406e222809121fe3a948108eb1203e406c29c911f010e3abc06580cf282650a2810c5992831407e87f8ea5088a02443cc901b223e3abc9b083cf08e1406e13e9418935f0afc16189af1d4d40660b78208a02f067475b501386fa0f0a4c3c03d25a90f060b68e9e86ef4d1c0678033079905668098ea7030205641e080b9017e030c15e82c302b63aa475d90eb0dc2478c70a83771d6a0f5c4ed8ff31d65056603387850f1243ac3728f57130e05640ad8ea11d46000c05b81e5012a01b47568e1505be0404778901d24e23ae43958eb48783404c75381810782385407783df23c61b6c37e94428783060480b844707ae03dc1e0800f23023a8c77880151d71405e03381811d6a0ddc060844f0896056c75d8eb30e0a0b8404c8fb70eee1d2c3b192d11d5a3a8c1ac943d0686466c33d910c86ef132c9288eaf009a452413e8eb907ba276c1e08eb306ee502a809c181057e0c8480b821f20063aeca2387310e6a45b487587890db63d5c4c3815902b63a847518013000602dc0f28095078201b47568ffb1c2a0b8c80e8eb49fff3bc47538101282224cc75b8eaf057e06041908fff1d4a48dc75a92150f0a1e1c875915f20310046008825e9fff0c840c0821f2006511c39a878924a13bc623b89af8b2a3aea23bc6011ffe11dc74f90131d563bc40b790171d4e09f47ff860108ee3a7c8098eab1de205bc80b8ea7034a3adc227810112663abc1e892510f0a464c875879d135e0c6418e8ead05be3f724d7c06302b2056c9a881d903ca025475682df203a038c75a845b135e483a80bc2c3089e0c8412e87310e6a43ac3c4903102b1404e7ff844f25660a1475794111d6e49443c2878721d6457c809816f202e3a9c16683212033097c0088158a02f040480b83191fa5405e0ad81e52011404e142942c9de3040480990c100fe3bc475a50138202507c7578fff00963a948098ea704fa021a809ce3b0f0e457c90144779d763ffc0808199283e3abc23b8eb5246e43047528087003a0a1413e8f711d563a9c9ac83191c7646448014477833211dc9ca8eaa88ef3aec2278fff02020664a0f8eaf06f23fec1e091930f3a07a431b80f708ee14e410d4fff9ffe405c74f4fff898a404c75b81a5272a11547558fff1d69) (ReplayFast.packedGroup 6 0x3ae414b80630b8a3ad41cf8ea905ba4b421cfcea704aa3ae41cf8eb1034a171475a84771d5e0fa414b806325a2037417182d71d5a3aac30386f31d3e05acb6783190e5e3a82379c323240e1cd43c484c528b117160d282551d720a5c0808063002a3ac423092051d524da40d28ea704aa3ae417182d71d5a3aac07b8639063643b487a9206873f0694230839f04aa3ae414b81010b8a3a7c0cc922523d60b5c14445c584aa3ae423b8eaf07d204042e291eb1ea658540c08a5c8b8b3a9c0d292051d52118412a8eb9052e05bc3038eab24860b5c75081e7220111de0d282551d7211dc75a80151d620dfcae0447784aa3ae42df869b03323a7c26586a925523ac41ee84c51a65069612a8eb9034a434c75b847707de0f7475a92a91d6111de12a8eb9034a434c75b85bf0d363a9c0cc8e9f064205bc75d84771d4a087c90187350f9245e42e28eb10c660dfc7ff45bf809a1bca23bc1a521a63adc12a8eb91d4e3aec166839f04fe3aac31a85be834b095475c8ea71d760b341cf8eaf1de2069475b83e908ee09fc75585bf8d3617143f2916d0f161c6c12c91d71d5a3cb42ef8ee8834b3aec7788eaf04aa3ae475381a520163a947a9847724060f9439a8eb50f92152c2df86930a09402e0d2923a9de33abc12a8eb91d4e0e7c31a8eab04fe3a947a992030e6a1f24366896b9e9a3ada366c3e90d36170a1cfcea702020e7c75d80870d9a3aac12a8eb9059a06940cc8eb71d3e1a6c190825d0e6a1f244b5914922c63ad24b5ceaf07d2170c8648f528d9b095475c82cd0c6a504475b942d03323a7c34d832104ba1cd43e492b70b8a3ad41f491491d5d11de7528f532ea90e7e753810108ee3aaca088eb7073e3ac49028ea9010e181e11182bf04aa3ae40b781991d3e0c8412f87310ec2466a1cfc2551d72504475b82bf002a0f7475a91491d5e0e7c0cc8e9f098a0c84366439f84aa3ae4a088eb7002a3ad48a48eaf06f20f7415f810100fe4d9401b8ea51ea6087c1cf4477820211dc0d2808688ef3a9c23b83710c0d11de12a8eb71d721aa41b88ead06361a6c5af425582020954758847712d63aec7568ef11d560a1494d4607a02a0cca12ad1ff04aa164c75d42558202431c752900b23123ab4b9791a90e921cc43b090eb050a3aac18d8255268a3ad484b8e9f0c0e404475b50978202431c752900b23123ab4b9791a90e920a1475593451d6a114c0f4819925114046756814b03020794199834302b6152484b500ba3123ab412a8101282224cc04380831d6e3abc0cc80211d3e0ccc1918b4d07c63ffe85e8eb49de311dc7788ebb1d4e485475b90111ffe111c75a864321993ffe08089331d5e3bc475384771d7626bc80592511ffe1e1c74f915f241d4856808941092d711dc75d872b1d4e118c4b5520faec6066418c93651faf400c752472b8202485404182df03d60404031827504fa3a9475c8297241e038c758872b08ae3ad479ccfd7002a3ce2395c29700c61cac9688eb4a42b0b7c0f580630036012c0268ea51d5e485413c827d1d563ae49078eb106f23f5c75a81091d7618d47ec5215a42a3ae42cc85951d6211dc75d5215809a3abc02585b5241e3d4cb0a8eb107a62dfa907c063020207ac14b82df08be038a8c4c45f12d5458e31992b68c0f07941608f4d1c2a03bc8b3817d1d4e46243bb874b06b20bc48588ea9011e1c043039162a41713140c0815aa40b11840808063012e0b749b451dfa2063a92808c101218e3a94b9791a90e920a1475582cb08ee3aec8ef8ea9012e0b7490280df2021481616e80970202018c86d51df88ee04048638ea50b6a37dc15682ed05d603dc9cc496b8202431c752806303d625ac7549205050a3aac15691df1d6211dc75d82e31f6e038c80588eea3bf018c080896b1d52431c7529205050a3aac162821f04aa477c12f872d22f60a7c2c98ebb0bc63e6a902c063020207ac8638ea504aa504449980831d6e006c01080e305c63aec1e68138a3ff166475351df86320404753832123b33a7c7b8819924fd475e0798ea301ee3ad405c80e500c64fd412e82591d52087c04b8ea506360c847568e9f12d648cc2298ebb1f8e3ac27dacfb50915474e07080dd0d6a14d429c85490a8a3a8c75b817b0411469616c8ea9011e0b4c75582e11d76017415d80e101ba03dc22486370dee1bbc3bc87090c1618342f186b51d6614dc28485191d424d441a281bc8023079402e832323a646548d291a90021474e005800d2775472631b80f705760b7c16d8ea71d523f0c75293f521ea3f7a8e2c08f04464cba7abc2bb05a60b547538ead04460c8c12f87031ead4646318863722af123475a46dd83ba077c74f832b1d590bbe04785a51d6201842ca8eb901ca033c06580cd018e1b7470a81050202440475a8ea31d56111c31c82bd055a467c177874d0f421e3c4c08eb68dbb088411c85a51d62165475c80e5019e00f41f0807125aa1b6c36e86e31d6646ac8ab87250e963aac15e82ad053e090c17785df1ea618e41c08eb50866106a8abc10b1d6a455c8c6c44708923ac48b1c5a51d75455e0838ea302163ad407280cf019600f404791571d620f6c80686e10e3e458c05f82c705923ab475d859d0b46461c74f81770d8614d429c8208a30f0cac0b6918182425aaa8b1c05b21f21f5474f81db03be3a84756832b2685))) (q (ReplayFast.packedGroup 6 0x1b367578f530d993c5e1618f4c9de301fc7788eb904f609dc7558ea501de478a778c07f1de23aac1398ea5007a50ac0398ea307c207a47588e9f0b4a3c5c75d4ef181be03bc96680751d5e0f844e3d2631d61079e0f481e71d3e45bc750415b81de0b044e382ad1e9501fe0fb807f002a3a8c0ad8e9e92d705e4751407f9ffe3a7c70a80ed02ee3ea475d807f044a08b47528ea9007a01b4371874b12d63ab4778922b1ee13ea670a817701da07647ec8fa9207a0004001803d22e23a9416182c91d564d9c754503d82ee3ea407681d9207a01b40059376a07b405402d81d901da3ea490c91551d420b3c0f88eac9fbb00f4752415b82f207ec0a580cb02b606ac043415b82b6052c06587631d6207e475696e502b23a9411290c700fe54d23b1c0df01965074041415b819603747ee407f8b2a3ae42d28eb10c02032c0ad807f1c2a0f8450343c583ee07e40f68e9f1de23a8a03fceb900fe447c02596151ea6284a0adceb901ba09c418c81d902c23a7c0ad81f903e607b47568ea11d4645bc778870522fe1a9c3bb874b0ec61c7475580f3058250f41a1901906b218e4ae5415b81ba09c40b08e9f1d720c640ec815b0e0e43ac3c486e1207a38541f08073000e0f1281ec0dd04e21a9cbb04f719d723dc4755501583163a8c0f4901382fa3a7a808c18b1d453f66227844d20793c5e0fc8ead059e3f6400a827d04f23a8c75c8eab02f218d4079831d05e21d248bf916f1e2d402e36d86fd25793f6670a817d1fb23ffe0f68ea29fb307ec7788eb91f9709ec1ba4fa983f23e8e18e8eac9ee3032c94d4f3980b215fc1274ef19d5a0c747788ebb1c2a03b42d28eb107c201d436d81f30dfa479c7504f2d9c2a3ab416080ed1e5a3a9401e89c7055a3aa411685a5054e3ac42f992d51d653bc670a80ed1de23c5e0f98ea09de33ab47788f391d62113c78b4f399d5a3bc478b844d1e723aca7a6c63505e13ce61c380df07993cb60fd914f06e93c5e08a808d03b20c748b84ef1859e3ba60fc8eac99d3498c757498580d20a5c071935305760b7c16a8ea91d4e3aac047822304b203bc99787351f461de41f992731d6a178c7d48eb292d708b475482251d4a00ac01282ef24e11f961168ea9044a3a94015802505923aec3c292708f171694758478585920bbc75d477183ea05b239cc0b90ee21ce4755477187c20df406183c30f121b941dd80b90b6a0af403a8ea902fa33a474f46f3852e1bcc75680c301720aec2da810b240220842288eb11d660df43538e150e561ce68a789871d491cae1958e9f02fa4172379c2c1059e3aac75d810b08ae4802353c10304f2020c75c804b009a58540268eaf00963d4c010827916fe0f941e9860d9d6a181e85e8eb084ab181c12a8eb48c0f4acc75783310652163c33b80151d460cac75686dd01ea166430383cf1d61181e2cc85951d623aec030844706f20b3c1e19193232a02340e18ea08b8b00f41f9900d0db61dfc8f9858588b63aca23bceaf06f23f6223ac27904fa3aac7a28eb8873f18c435a860c86ab163c19683250cee4acc757837905be3edc00a8ea303920f3c75983c30f0a43ac7e5415982b23ad41a9c061002a3a8c0ee8179088e03d41cf8ea7063a0eec23a878508ee1c148bf87770ec61c7480d834304063aa411682d906a6023406282cf1d76168c153859526663ae475983d920250d4e0ea870f21421d94973835306aa0b3c7254477802a3a8c0ee806102aa002c9a880c5012a07cc16082cf1d563aec081922288eb005475180f502f207746fb90eb0e3e45bc9818202873f0c7410f82cb04be0bb639891a921d64654110c00b02a9056618e80151d4605e40ee81591d4e087c165825f253a1cc4750877506b21ad40f9898482b300541a781591d5e06948a44159820a00541a7814b02b25b94110837504ab19244124221872200541a782391d7216141e9856f16fe069613c837482b300547e98374802b095475c81a50e563ab41108eb1002a09d47528f391d6a0bb40ac8eaf1ea60f4c1cf8eb721a200742c48f7118b20f7618e8e9e873f069400a82751d4a088475882ed04aa3ae479c8eb50e563ab414b810100c6476418e839e82b3069400a82791d5609d475282211d621cac75690d30b7e3adc0cc8e9f063a13140ac42ed84423ac412a8eb9034a005413a8ea51e723ad414b806304ca4b4200ac2551d72088475894111d6e0f740d2872b1d5a0054bb18e9f063a2d3200ac2551d72504475b869b04423ac400a8eb52292069414b806306320bb47528f53073e3a7c19886a72c2a2f2a1cfc4c502b23aac16992d085db0c641108eb104aa3ae4a088eb7002a3ad48a48eaf034a1cac756804b044a46c41278e9f0ad6079490587050fd21b3214ed2851d4908860d282551d720a5c080839f03d206642df8eaf04423aac13c82d32402504441084591d6e10ec4db84748443040412a8eb9052e06941cf85c51d7618d422f8477034a09d4752872b1d5a0b040f482551d720a5c080806301c63f8c1328ea9258a0ab41108ea105da1ce414e45c585c23c5a23bd015073f06943958ead04aa3ae474f8f4d08be3adc23b831d073d11de0d28063020207b412a8eb9052e038c1708ebb24023aac15d872b1d5a1d7c3a4875b0ee207b40f2831d06b24d1435a8eb50a9214d21cfc181233506964b581a504aa) (q (ReplayFast.packedGroup 6 0x1c00181550e0e45fc3c4881d1d62169475d8f2b88920b3c8ca411180be088c078831b22c2481c75091a92036077c0f28ea31d3e047c812811124ba3ada774c2d1257d34562d28ea69343118403f82d72202006c14b80e71d7108867538eb1043e45ac39890eb2352113c166816f00be005475180a91d6a03c409c8eb7033a1e3c74f91950642088209cc0f11d4e3ac410f916b0e6a1e8400a8ea30272260431b86331d564acc75c494f82160a143cdc0870ec305bc054472585ae46ba382c73522da1e2436d83c3000e01ca303c285201d0f161ed86ce83df0b4c0f3c27b060502a60ec8eb1002a3a8c22a810501523adc3c78545091a079c00a8ea30c923aac07986431d760b0c22792371d4a18c4082806100c601fc0f78ea71fc63aa404782ad233d07be3248eab0c863aec16192371d4a04140f741e788aa04140548eb70a8a1234031807f1d720a5c07181e705f23aaa0f3ceb903ce115408280a91d6e151424682e50c99079e0318455020a01fc14b80a91d6e1514246861d0a6902a6082845503b20054751806300fe02a475c829701c6079c75580f3078a3ee417082dd1d5a3a9c75481df27ea1cc48d4871f0e92082475f85391ffd0f167558eb9020a3ac475d8635078a45249428476878b3ae4031810500fe0a5c07182671d623aec7538fc70511079e0318455020a01fc75c829701c6480416b85ac8153041422a81d91d62018c03f92371d4a02a4755828525663d4475780e324020de41e882d71d4e5d0475d40a9a46e3a940828455002a3a8c07989af03ce452413e8ea703de3aec7dc86431d5a12340ef972f0a7202a20f7c0151d46087c079806300fe45ac39891a90e3e1d247a682f11d5246449a985391d5a077c10441e785ca48dc752810508aa076400a806300fe079c759809901c607bc75d8139040f0b7c1ba41ef802a0b947dc837483cf07647588eaf07a226bc00a8ea301e648dc752810508aa018c03f81e71fc609f475482ad166d079e758844b0122018400a8ea31d4e04e475d8fb91d5a077c8ae972e83b30054031807f08be49ac018802106fe0e1c0f38eb9040e43040ec81ef0355081e01080e71d5626bc00a8ea301e60e1c759809106fe3abc0188eb5087626dc22282071d6e14ec1f18471129e1e6c3cc878d0faa42bca1481db1d5a1424b628ea0840f26bc00a8ea301e61e3c2c985991d763a9c31b805f23d1079e93583871d6602441bf8eaf005a117c00a8ea300c601fc0f38eb5087626dc078844507ca294c103878f078a040c900910122fa3a9c15d8ed31d510f164a78eb501e216d40318eab0c725cb468a8b751d5a193c03e9270840f3ad41f280151d463adc29d854d1a1d079e935803108be0054031807f03ce3a7c0f7c20702d9079e935837f070e07640828021010200540a581aa83b310fc4d040f580fe0aec16191011d5501fe0f38eb500fe111475981ef1f4101fe7748f7100fe3a9c0f38eb501e203d40ec82cb04b70c8c8b940f583de3ac406f80911d660e1c1e640f181e203d47a541ef9ee2079c75a844700fe3a9c02f81d903da3a8c07a81f903e63ab4750935105960c8c046919522e246a40b781771c2a01fc75380cb23d6510475241e783de181c75581e71c2a01fc75390c91d4a5cbc10f8ead03ea3a7c190825a83df079c70a80151d461cc487581ef1d3e05e438241ef83ea3ab40f783c51d6d07be03f8ea703ea3ab40f78ea103ce385406580dd033a02048c2801f0d9b0a9475443c58e621d8439a83c51d72079c70a807f1d4e1b3490e816f0636466a366c1e71c2a181c75590c90f920f143668eb88c0f079c70a807f1d4e037c0658607091a14e43928fa91e561c6c7564f2b82de14e400a8ea301e601fc75381f503e23a7c9a88f2a9f5305bc00a8ea301e60764054c0a90e611c9606f80cb0c0e3bfc03f8ea7057e0f1475c81e71c2a037490e808123d63d4c00f8021006e3a9410f82590e5a1c9412182ad1d520a9c21f85f32bf5181e318807f03ce38541e28fa90c0e0b941444fa9802a3a8c079807f1d4e0afc06591eb02de0bc43a4917f0e0b07e47d48eac8c0f0f1475c81e71c2a032c8a48083250a3abc7a980210b122dfc1e98606878b079c70a807f1d4e1b9c75582bf07891b9e06580dd050a476a1e2c1e71c2a005475183c502f23dc21e2cf7103e63a840fc8ead00fe3a9c19191cd0e0601fc75381e71c2a48dc7eb41eb8b263ac20f3c07f1d4e0f140768ea303d207ac74f8ead064640540f3870522be1b9a84bc64709190f1603f8ea703b207dc0fc81ed1d3e0f147564ef1a0623aca1e2d4611d4501fe1e2807f1d4600540f490131c291e2e1f0878a80ff0f1403f81fb1de2385413c81791d3e07d41ba4ef183160f1603f8ef11d5609ec13c83c49de33bc482ec0f301de3d2e75180151c293bc67a587490dbe3bc470a801505ca40f60fc83749fff18c42464fa983ee07cc74f935125793dc60fb8e9e9e973d2c03f81f91d5a3dc413b83c5878a3ae27b8ce1502b63a927a5cf4b00fe037400a827d04ea3a8c75c8ea51e2e3aec7a68ea9045a1694758806103f23ab415385f31d66024422590ae9e9701fc0ec86db0e321d147788e15002a09e47518eab01e6082429c8f4a9e9b0af415691e49e9701fc13e8eb904f23aac00a8ea31e9650f47744f4b81be032c318863922ad) (ReplayFast.packedGroup 6 0x3ad475b8eaf2d3e066c219851d046105c603f89850b2e3ae20b5c031080605ac1e68eb082d7164475d8029004601fc20180e301ca05ac75681711d4e047c7508041089e40c475181db1db940c6072801526b63f167fd84f51c29164603f8121024605ac756859120623acc2cd8fc51d6140c62f790310ced16468ae8029004601fc20180e301ca05ac75681711d4e048c0908041006218bc2cd85910c623ac475c8fc51d66106c21084832e623ad418c844707b211cc923825c9f8b00a4011807f0806038c072816b1d5a05c4753811f1d4201042258edd03b63a8c00a8fc526b53b7602f808d22e61bd4ba9831922be3b728b0c31906d545760b586c31d59455e0908590a0631afc197836a8807100c80bc45f1d61100e22a8eb502e23a9c81884031d52405c876c4631d75405e111801d22d61cd43c4901706fa1612818c16b1d5a05c430690311c2a03bc0768eab215f0dc4751503181e23ad422980151d4603cc755894f0b59100e22181711d4e047c75080410806076c751845f08aa00547588eb51f8b38547fd932a8807110c0b88ea700be047c750808d0082007437a919522be464c2318ebb080611642288eb11d6a3f1480bc443019e0f0c40e83d71c2a405c0404403823e3a840b88ea708c600bc1538eb31d76110c046804100be1bdc3c8919523261bd43fc85df08be11547588eb506fa182c1e1846b080505ae0b5846320621c2c0b5860d023e3a840b88ea702460484017807f0b363ac486890af1d5143460f18041021e00c411183451da64fd40de844b0e5a1424759917b083e177c15050af854e17c42f986770a3a1af429b50318242048c0b5811f1d42078c046804102e23a9c02f860d018a1cc4017859b1d62112c75993f50e0f40c4754460d804600a403f80e501e2038c22b8eb482d7008c014807f02d6167e07280f10c0e038a0b5cebb02e23a9c02f811f006201fc306868d0d2205ac2cf86091d42078c0468041018a1c7c710816f03c6008c014807f01c614d429c821504123a8a2cfc11f1d4205c47538041005e0a9c754831b0b3d183675d811f1d42078c0b88ea702460484020802f0cee15841538ea91da600c4304c449089e18322cfc1e300be02341a29207188e1cc48d48775232a18241ad4171823e3a840468123024201040b8831906620cac33b8ead03c6167c758806104d2408c2b08ebb2226113c75483450e0e2db637a877724711c1e8898ea9004600a403f80e501e2038c75a84511d66178c5b643c5889e11d41e28e148b3f05c409081230662167c33b4171824604840b885a79d620cb62cf85a70ced05c60918121005e408c75d8271023e3a8402083bb02e20b1c70a86cf08b611547598eb5065a3d02367c0f10c0f115475a42c79d76113c03083bb011a0054303827d1d463aac75c81db01e61bd43a58f1682e3048c090802f20463aec1388023005201fc07181711c2a11d40828eb482e300a4011807f01c603940918121005e408c75d844f00c209c408f8ea1011a01040b882c70d9e45541f0803d1d721bce13b8ea4858f00a4011807f01c6076c751935b26d63d020b8c07f02de05aa020c17100823aec1638e9f0242048c81142c780520aec011807f058e010475d802f02e21bcc31180e30b2a3ae4307862104e242bc75880bf021e1c1c8638e1502fa055e03f8157098a14d475b85470a8a0bec08650c7802a09e4082807d1d463aac75a81790c720f6453050c180fe05540ae84c50a6a3adc2a3896a8e0f00a415d802300fe0b1c0208ebb02e21bcc31180e30b2a3ae431090af1d62030c05c8031003a1c1c87587890dc2261c1ec83c3000e0df41bc80711d663abc29b8e150a2a146498a83b32e924faa4c3ceb526b604147518e1502ee0f8403a46f380823aec163817100fe0c3c31086232046128429b4041858e180402092ca865b3ac4138914f0c0e09ec7528e15130e3ae2020c2c31d560b2475482cf1d5a18048578eb1058e05c415d8029005e01fc0208271229e181c13d8ea51c2a3ae471f93330de646dcb7b8eb505f617149534041858e0b2475485f505863aac1678ead0c0242bc7588171018602fc05c810f06320c3c195832d0cee3a7c25085a9008238544a783551d6901060be92c902aa3abc875853128661b8475a8ea507b60102857d0af1d66116494350af87ee0b1c0b885a525950b1e0b882c71d760b24177d1131d510b1e2318171018602e415d8031003a008c014802f00fe038c1538ea9057a0b1c7558ead2202041c70a8ea30b2a16742d282ef1d723ac4752914f06325acc195872b0316049c74f800724323a82811c59d2dc505c675382cb1d5a0b140b88ea8a0370b3475d807f08ae4112073c601043a00cc017801f00fe159480d83190d2209b42d58ea702ce039c166825f02de38548b686db217a3ad4078972923c63abc752857f1c72438c21e501b805e405603f816ca01f0c34ac595969fff017402f90231d3d3f5e224844f089a3ad47588eb3013220823c5cea301ca05dc0ee831900fe3f5c0aa90eb0dc201d43c586fa9faf043c0e093509f7301fc13d8eb9052e3ffc17d92008027079402e80f10db61dfc00580130faa0b2c1608ea71d563ee47eb8e149fff11842e28eb09faf169440e8eb09f7316543534fa981e201bc1ed83f31d623dc62cc8eb89e9b079402e80f10002)))) (q (q (ReplayFast.packedGroup 6 0x1ad4104815106b10f160918ea107163ac42848519105a3aca037c00705b23aa4047804105a63aac82e811f1d3e017416f8ead03ca1bdc3c882e11d7603840918ea107163ac403784c51d6e151c1e490d91d661424416406f802a385400382d31d56417408f8e9f05be3ab40f282d91d52023c0668041021e1e0c0b791e102fd001e0918ea1024e04942008007078a0d6c1c58eb100de38541ed83c70f121b941c58eb107b6047c74f840782fa01d2003c3c502463a841c58eb1023e3a7c02084c51d6e001c0a784071d7601bc70a81771d46151c1e486d31d65101e0918ea1024e04948114007878a048c7508127024a001c70a806f0803408c75d406f82463a84093838b1d6200c400e8023005200bc23a82712d66163c75c86a71e8a3aaa003c38b1d62047c74f83c506b60104037800703ba07947ad43fb88c61b0c9b843c988b63c2a037c38b1d620f6c0918ea1006201fc04880011d6601bc22d851908321b9429784210f4214e4238400780ba1bdc9088789000e20721e2c35b02463a841c58eb1023e3a7c02e80410062008c014807f1d6a4b4422a8ea301c607740828e1502ee0f142628eb70a8a14bc28485191d6602441be86ef0faa48443c686db007e00f420089871d5e3a9421092b91d710f160918ea107163ac408f8e9f0082043c3c186f101220f547598eaf0a3214c2163d0091d4506f6017808f01223bc4754416b82f21e0a0abc5f307f504a696f97510791048e0b58ead00520f147558123004601fc0de80e302ae3aec0948ea7023e0e2c7588e9f0d860b1c2238fb726b638547519161103d0b1e0ab8ebb02d63ab436183c51d56048c03f9161078a3aac82e82c682d70f1475581291d4e047c74f832302d50f160ab8ebb02523a9c08f8e9f03c20104014807f05ae18340de910122ce38520dec15721d905ae091905d02ae3aec0948ea7023e3a7c0f0808d07163ac402e8041004600a4017807f02d61bbc37a87030f1a1ddc7548463054e038c2ef85f31d660df420385092cde1ad41ac416b87163ac408f8e9f004600a403f8443088e038c75a810526b638549ff8ea2824741740ab8ebb02523a9c08f8e9f03c20e2c758810f006201fc07082e305ba3ab47548323068a048c38181bd08961424759841f0c5214da0abc1291d4e047c74f81e107163ac4020844f02d60f14755905d02ae0c8c2cd8eac878b05ac070838b1d6204a4753811f1d3e0784087807f05a20b547548ead1eae0d1419184c51056055c75b872d01e21c2475a9415037905ae1ad811f1d3e04a4753832102af0e2c758844f023e3a7c0f08041011a04a48b98ea6825306cc1c58eb1023e008c014802f00fe05ac16f835b0b3e3aac0ab827106320c3c09484a1058e110c22780e31d761b0cb3742c7823e3a7c0f0808d0082043c8b8870102f23d2a0abc1b302d60b7c1ad811f1d3e0784046838b1d62017402081571d76169c163844f04ee38543ea8ea50db605f48f14157878a3ad40b582df06b6047c74f81e107163ac40878023005201fc2ca845702123ae40718ea3130e041436d8e150dfa05dc3618156878b167c755816b05be0d6c08f8e9f03c202341c58eb100ba010422383c50dea3aec3a585951d7218e4178459f82d60b7c1ad811f1d3e0784046838b1d620104017859f1d6a18248e0914f078a09e47528ebb1f723852304c08d023e3a7c0f0804102d60b7c1ad805d07163ac42cf8eb5088e03148758fcd215d167e0b5802300524a5a1adc023005201fc2cf416b823e06ccb7b802f0c123ae40b5905d1d5609ec8e0830f066d05ae08f8e9f1d5a182475c85951d7605ac02e838b1d62113c0f08041011a1bd43bb87d50e320d6c01786cd0e07047c74f808d03c2010402e8b6c86b7078416c91a51d523ad48e9835a8c133ab40d9838b1d62047c74f8023005201fc2da85a705c218343048443088e038c75a935b130e042c0828ea30db63aac70a86fd23ce05dc18c8f2c8c13047c1c581b30b6a169c170860d1d3e07840468eb100ba01040878023005201fc37a86f70faa03143bb87890db643ac0b5846301c6261c1ec83c306fa3acc30486b5218118261ad8ff28b4f5bdc7bf85a90ce204a22cdc2d505b63aac754905d1da5165e3a58ebe8b2341748e244399d5a4d4c7544403823e3a7c011802900fe4a5c0858ead24020c8c75343dd86423a9a1c5c45f250d0d5eba2800504bd08c621c917282e31c0c903416b823e0f72091c70d0eee0e2a08fc16b02e23aec1708ea705ba3aa411182d71d5641741718ead01c2047c7508123024201042cd8eb121a21ccc12c417182d608c475582d505a20b4c7568ea91d4e05c4396929882e3047c750816b04623aac16a8ead05a23aa41a282d31d4e088c0b880e10082043c018917b0e120a840de85df0bc6142420f8eb28463048c09082311d4e169c087811f1d4205ac1188ea705be3ab416c8ea9068a05c482e808d0082100c70a805b089e031438581bd0a121dd417283570dd61ad475a90c306e9100e0b582311d4e0b7c00a95ea846300c4304805f20ba05c40b5811f1d42023402086f522be08c47568171023e3a84046943084630b6c754822322d505c60b580e1019a047c7508123024201040118029016e03040ed81e31d463ab4938801526da0b7c75d8e151d563a9c0b88eb109ea3f041ef83d521fe) (q (ReplayFast.packedGroup 6 0x3b623282bf20ba3e3c3768eb28177156c2c34071807a0b0c82e84f500e23a9c36d8067235601fc161829f09ea3aa47f18ea680df01bc7558eb908ca02ec066935b020a3a8c70a85951d4e043c75480ed057e062c82e8319255e477a076ceab1d46385475380ed1d3e001c80a410f80de3aac2328eb901764d6c75181051c2a165475380ed1d3e001c03f925500de3aac30084651bee4e6489940ed8642207a05dceab08ae01fc05d8eb7021e053407180971d5203b42ca8ea6829b3adc031806500d238540d6817f1d620f7c42c40ed9d6e4fd415f905d01d9043e82e82bb05c60b741708ead1d523a9c18d920701db46a48b687490db60bac1568ea5246e38540c8807507be07aa05dc64308ae151424640739f0e3852037ceb90c86115c085894f0b2a164c70a8ea71d62122c24690f307be06440378eaf08663acc225837d07861c143c493f50dca3aa40398ee91fb901be01f837900fe0644a2980731d3e1b6c032877f016e01bc1e1406b80ca01ac82e8eab01e23ad403f829701ce485a05cc29720ba3aac0788eb500fe01ac07388211d620f8405d80b91d3e404c90b80671d4e0c84382825c81cf38540768ea320ba3aac0788eb501760394003807f01c20b5c16982d11d763a9c75493f50e6a1e240738eb107c2043c382837d06f205bc7598eaf02ce10cc0bf854b0911039e70a905d1d560b4c75382d71d760b4475493f522da1b6c39a87c905aa3ab40768ea302a205740b7819b1d6e053434d83f50b8601cc2b58241006e3a94073824e82bb001c03f816682a33a7c82e8eab05a63a9c1688ea927ea45b436d873121d60b5475680f11d6a05f495e800300e60fb49548eae829b38540a68ea720ba3aac032871b0e6a1e2417a807f01ca03c475a829720ba3aac3928ebb1042038c7588451021e0df4759414d852e417475580f11d6a01fc03382d3242d04a6169827106563a7c0be81291d6201fc1bc814d1d763f5c96480ed215d0536033807f0b2a3ae40a68297016e3ad20a6c0f1088e1caa094c2d304e20cac74f83250d220c64033800700fe16942cc8389065a3aec75c86a71fae0a5c7328e15104200d40be8eb5006e03c41f98fa924321b8c3728ea10fd21e8495b85c108e63adc2b5842102523abc4db84590a361062094c4b3075d049e2cc8eb082474bf4750411fa28a3a82087c3e12691010603f80670dc61d2c14b80e324020b847558ebb20ba3c5a008ce1501760304061804100de01fc00880b785ae485a037c099052e3acc75c844b03d50106033910c80233a8c70a8eab0022110c03f80e300823a9c037878b1c2a00440bb8f2d0df501be70a80411d4e110c03f86c30a6a3a8c70a81770296151475b81a90b4a1654758829b098a295a020c0bb0182030c8b3401185c20b8c75393ff1d59001e03f8029004600c408f8e9f07163ac40918ea1024a049c0038443089e112c2238ebb1d663ad428c841f083217bc33b86bd2186501c751854508f23adc17082d705c605ec7538eab1d5a02a49ff8e14800f048c750811f1d3e01040878023005201fc0378011016e3aec0de846301c6001c75a935b244e04147518eab1c2a05dca074007802202dc75d81bd06b601bc08f8e9f0082043c0038ea303ba05aa003c011016e3aec0de835b00de001c753838b1d62047c74f805d0082008c01480151c463fec70a8eab21ee04a43c3878922be1b941ab814d00e904a61c58eb11ff602dc75d80151c2a047c74f804100ba01bc008835b037a43dc4ed8f691d6502de008802302463a8405b8eab244e3ad41c58eb1000e3a9c1ad806f023e3a7c020812903ba3a8c00a8fc4816f0e2c75880071d4e00441ad806f023e3a7c0208023005204a40ee8ea3002a4b4470a8fc11d69004603780071d4e0e2c758811f1d3e01040a880b706b23aec0088ead05aa0b6c7558ea923924fd475a87350f124dbc71d8eb30a623aba05bc0e100de001c753811f1d3e043c05b80f120ba3ad4755840305a205740b88ea886b301bc0038ea7023e3a7c020810f05c60b747568ea903ca0c8c906415180de001c75381231d42047c74f8041021e1464759809102a20d6475d82e31d5a07948fc435982a2048c75085191d66142403780071d4e0e2c758811f1d3e010400887811d5a178c16d8ea882a30384037811f1d3e043c05b80f120ba3ad4755840305ae0b440ae8ebb1d521bfc3c683c480df001c753838b1d62047c74f807f098a3adc03780f120ba0d6c75a8eab01c2151420182d705a214bc75d8ea9240e47ec1e2406f87163ac408f8e9f098a3adc0038ea70082008c014806f03ba07947518ead002a0fec70a8ebb02a24b4475a8ffb09e90546070836326e101be08f8e9f000e3a9c190806f1d5a0e2c758811f1d3e131475b8041021e0d640a88ebb037a0fec4b5917080df047c74f80071d4e0c8c1ac81511d7606f4037415186b2001c753804122e60e2c003860102463a840188023005201fc04780911d523acc22d8519083e038c0a8966e86b3001c0918ea1071600c403f80e100de023c0488ea91d660b7428c841f0a6e05462fa94d480df001c753811f1d3e017402091952352010412e4007800e0b6475482e11d76023c02082d31d56417408f8e9f00ba0b7c75681e50dee1e441e287d50e321bd43bb80e1021e01fc0378ea302d6079429785370a72) (ReplayFast.packedGroup 6 0x17475c829700c605ae03f90dc82b3017475c805f1d762684755816b020a3ad431c905d052e018c00385a51d4e0afc0ac87490e9a46a43d08259043a087c752804b006a0dfc1c38eaf1d660f944b0415980be3aec4d08eab00ba3ae42d28ea7057e05ac0828eb50c7205620b5c05f1d76268475584610152017475c8297002a3a8c031807f01c60aec17082dd05c63a9c7548ead044609648d4874924560a7207ac2c32329017e07a8eb500ba3ae402f8eb1015204e68a48eaf07a602a48a4810500ba3ae49428f532c2a2dfa07ac05f1d62017475c8f451d56040c31980a9219224cc23b405f88be017475c829700fe017c75380f51d56040c90040f58152017c7538377002a3a8c07a8ead03be05ac75a8449027105ae05481050f3504e602e8eb90c6a0b9430080a91d6a193c46988cf0dd503d602e8eb90c6a0b9430080a9052e005475182df203a09c475a864f0dba3ffc22488d30dd5017e02e8eb9052e03d400a8ea300fe017c06081df03b63ab47508e651f61017e02e8eb9052e03d409c8eab20ba18d40ac805f00ba3ae414b8063000e1d243a291a925ba09649018eb3043a3a941c3804b006904e602e8eb9052e018c03f810322fa440475482d51d5a0c6c9fa872d0f1a040c054800700fe1cbc75091450a121464759844d06f620c2054c0a91d5601fc02e8eb9052e04e417a910082731b3c0548eab04f23a9c02e8eb9052e01fc0b5910102720b34876413980ba3ae414b807f01523aac0b5910121da017475c829700fe02a4755816b2202110c13c8ea700be09fc75280151d46480c8d481a9232a11543c7845f1d6a04e475b41a98c02024475984590b5905ae0548eab04f23a9c00a8ea305760b5c16a82d11d763ab475481df1fb23b4a054c0a91d6a04140b581a9037a47aa0d4c05d1d7206a475d829700c602a475a810500fe05ac22980e305ca005475281c9040e3a9a0e4c05d1d7218d415d905d002a3a8c10f82590efa46a415687491d5250f416d8eac8353017475c829700c602a475a810500fe05ac22980e305c63ab41708ea705ba3aa4003817ba30a40e20b5c0a91d6a041482e805d1d720a5c00a8ea300c6001c03f8eb102d63aec22b80e305c20b741718ea71d523ab4047822303be4cbc2258eb326824614750416b9d6202a475a805d1d7218d40b584770ec248720b5c0a91d6a09d47e38ea681530054751816b1d3e05e40ec8eb101523a9c0b58e9f04ea3a9402e8eb9052e018c7a283531d763ab493882ff218d05ae0ae80151d4602a475382751d4a017475c863920ba05bc0ce8eb707de1a6c0ec8eb113021e743cf87e70e96171c11f82f28153017475c8639000e01fc15f80a91d3e05fc0ac874d0f424ad475b83ef200a05b4816816682b3417417840f9857e111c1ec90050f3a464c8d4927881530afc82e805d1d72005475181dd01523ac422383d92ea502a600a8ea303ba0afc02f805d1d7218e482e80a923d211147cd40a981223e6a02ec0151d4603e474f805d03ba02a475a80f102b20a1413e82831d563a9c7528179135e0c8480187312352457c875871f0e92055410482f10016119c37a415982b23aec0f580151d4603e474f817901523ad400a8ea303923acc0038241002a3a8c07c8e9f01523ad407882211d5626bc22381dd00ba46548c981a904423aac4d780f91d3e017400a8ea303ba02a475a80f1088e46548bf87d50e32056475d81c91d66117403f90190a7214bc29a85190d864d4495e8eac82b3088475589af01523ad407880151d4603e474f81dd00ba112431b82551d62056475b817b1302131488541599d6202a475a815902a205aa12ac0151d4603e474f817903b1088600a8ea31ea202a475a80f101f23a7c0ee805d0206095475d84492192021c0bc8ea50356088475885991d4e0c8416682ed200508860548eb507760564110425581523ad400a8ea300fe268412a8eb103923aca054c0f91d3e005475181790151082682e820884ab117416b910081f3001c03f816d02ce1d8475a8015037a3ac475181c91d660a6c07c8eab04aa3a9c9598eaf013203c4816845b02e2440415d92de85373a8c0ed89cc81f303e4758815d037b05bc0ec40f9800e01fc07c83d7256a3ada07cc0f902ff005475180070a76408207cc0151d4607247598007037a3abc031804d1e2608744d7846500fe03e48d4816d02ce0c640ce817f04be3a9a07cc0f1000e01fc38e80f9041106f6003807f256a0f3c22389af01e206f4ba98ea6837b00547518eb70a760f3c232817f802a09f42a68b7c82b311d41dd8159232605fc75581bd02e23aba0dec933019e05aa0b8c44702e105fe22392b302fd05660de819d1d3e005475181c91d660a6c755810321923f4c752815906aa3ab214dc0151d46067474f81dd088e0184078800705864654120c08d204d06f623a80151d4607247598447272a021c88f808503523aac0678eaf00421e1c8c982c30c6e0f3c3fc879d1f6505ae75881bd1d4e3f0c752816b240506f67a28eb9002a3a8c0e48eb3013218dc161860100c6111c03080f108ca01fc23a93450e921d2c8c981a9033a3a7c0ee86f52e42234a0d4c447223e05fe7578171879e492a0a8ceb11d4e0544752821f08c63aec8b5816ba3523f220a8cfc321d9053636d86fd22de048a087c00700fe131474f832b02d9))) (q (ReplayFast.packedGroup 6 0x1047538015057e003c70a905d000e01fc038816d02ce0c640b78ef880e300540208ea7001e01ca021c0411d4e003c70a8015057e111c82e83db265501060078e15002a01c41708ebb00823ad40218eb105ca3d02021c59900e20b8475d801500823ad431b82e5001e385475c864f07e6099c5c1404180e20b6475482e11d76005482e800f1c2a036c75c863500823a948d080430bbe178c3a48eb30dbe3b0c9668eae8083005403882e11d76036c75c8635001e385416c8ea900ce001c112804104ce5d3475783ed01ce1c8c5c140e7801e385482e8ec31d5e4b342cb86e28083089400a800f1c2a01c416c8ea905c23aec07080d300ce001c75985e300824b347578059006a0dfc1c28eb10bfe0f841338b8081b7049c03882e11d76113c16c80e1002a41740078e150b1e099c13580db1d66039c757803f06f20f5496940e782a21c8c76140db9d763aa40078e1507ee178c2ff8b8107aa3abc79c8ea5055a2d0a038c06700fe036c75a91831d66039c0388eb081cf036c75a806700fe114c07182971ee101c606d8eb500ce005403f83f708aa3f8c0718ea9052e01bc75d85e301ce0a5c0378ebb1d72115400a800f1c2a123487f80710de622ea073c29700de3ae4754905d0c6246842fd8ea504ee233206dc06700fe036c75c829701c63ae480b800f1c2a00547a28ebb08ba188c75991f30f0e1d2c4f582ee81b70054172800f1c2a166475885951e823aea021c2bd1fbd005675580151d72010c8ff80db1d6a3aac0218069001e385403f80e71d4a03c475493f522da1b6c07c80e91d66026407182d705aa3aec7568449022103a60738ea501e23aa475593f522da1b6c07c80e901b63ad40218069002a3ae40078e1500fe0fdc22281111d5a0b54071858d0b2617fc75d85e3119903e6755845f008503c607480db1d6a3aac0218069002a3ae40078e1500fe45f407c943308b218c47578eb3007e0f9c4ca40e781b63ad4755804300d201fc07340e981b63ad4755804300d2005475c807f050209ec7528ea701cf039c36d916d2286480c7548ebb08c245f2073c00f1c2a03c4003807f23c605bc0be80b881b73aac00a8eb90086166475380151d721924021845300de3aec03f806922fa3aa416480db02ba0c0a06dc223001e385403f828105ea0964752882122da00f404a86db1d4250ac8c282c68087005475c800f1c2a3ac406d80e700de192475d80431d4e0b340ac815d257e3a9401e821f02720964074916d1d461b6ca15415d85a23aa416a8ead000e01fc0bd415986fa0de47da8eb280870054073806f1d76036c75c800f00fe019c13d82d3008648048be8f81012a02647548ea11d66178c4a183451d5a0cac1b881a7113621d20a8c433091504e6227919d2e82088c7528ee91d5103a60078e1507be12342a58eb681cf036c758807f1d6a039c75980e91d52025c8be92011d4e019474f800f1c2a47cc3c486e507b603c409c86d305963ab41b888d100e904e60ee81e5058d03a614880e71d663ac40078e151d6a0f6c06d80151d7201fc09c8ea70b1e165490085ff01d23aea09cc00f1c2a47cc3c3915f27e9039e75a80db00fe02649008ea71d62039c75d82d701c600943838447001e38541ed80f1058a4caa07cc2d10605039e166800f1c2a03c47de40db9d62003c70a80f91d6a03c41ed80db08ba3acc8f987890dca01d41b9901081b716142218eb1001e385407c8eb507b603c49e986c91d7645ac753801501b63ae48f991930f1207bc3ce86e50c62039c2398037007a4d8485b8ea481f3005406d80e123b63ae206dc0e101b6035475c800f1c2a01fc140827b1d4a3a9c01e84631d76480c8b686db01ce485c75a40e787b6403205cc1671d3d01ae8908ea280bb087c01e900d04861ca43714015802a01a403380650b6a3d54aa9801500d2019c0078e151d620f84753806528ba3a7a00ac0151d760a5c2da800f1c2a01fc0358ea70b5a0b3402e917d01c63aa407382d527ea3ab48b686db017201d40b7815d1d3e07941918fd9046102e60078e1507da49dc757406b802a0a5c2da807f2402117c7588f7f00d6181a054c16f02c901ae0078e1507c20a5c00380f100d63a948a782250d22407c7578171007e1e24372900c80d7003c70a803d25aa3acc22885c51d690176166800f1c2a110c02e901700bf0f84995405d801e385403580b8802b0a5c0b5400f801e00540d48eaa802b056475880a900ba3ae400a81391d690056007805f1d76017475c829700c601fc31c815105c2436a007c05f1d7603e475385a30b3a017475c81031d56041475a863902b23ac41ec8447002a3a8c03f800f1d3e05fc802879f0e9650f4030d1871d59003e07c8ea700ba3ae40818eab020a3ad431c81591d620f6422380e500c200547518063000e07740de90050f3a1e7c3cc91930e960f0c0b8943d001e0df47578ead0faa3acc02687e51e2506f602f8ebb020a3ad40818eab01ca033c0ac8eb100ba3ae400a8ea300fe14e40de82c11d5a1b0c29a41bd83ba0f642238061037a1dfc3ea800f078506f631c91a281f30564758805d1d72041475a83d9088e040c75580e5002a3a8c15f80f902fe3ff4ba941519d4e056402f8ebb00ba3ae414b806300fe06f4071845702a23ad20dec05f1d76005475182dd05c63aa475693f521ea50f20d4c05f1d76) (q (ReplayFast.packedGroup 6 0xf475282730491004e002810b1d6a0054753800d1d3e003c70a80111d4605dc00080c3017e03941678f4d1d7601b436d80131d810056000800705963ab4091800d1d3e0c8400082c51d520014064901b1d6a0afc755800f1c2a0044751817701ca49a490c90eb007e00f43708eaf1d4a01d4a1983f31d7100460008005020e3aac1608ead05863aec15f8ea70186003c70a800b1d62004436d911d021e0fec75b4011800a4d6c0078e15020e3aac0058eb107b6003474f80e5080d002e00082c31d760afc68a4001801a3a7c00280e5001e385400080c1001600549ad400b8002003c0208005021a002c75980111f41002e0068e9f001e11340054041800203040068e9f000a03940078e1502163ad400ad18d221900460068e9f000a003c223844f1d6a4d6c005c0111d75000e02081291d5d00060068e9f001e38540be8001001a3a7c0f08ea10016001c97e4001801600047538043002a3aac0068e9f000a03940078e1500b6455401b8003007e00f48b88eaf1d4a0c640354043800e02340914001801e38540068e9f02fa002c00080610db5000600280e5001e3854036805f0002010a030c6fd001a3a7c00392690245017e002800d1d3e0774751935b01ca003c70a972900ea3abc7fd92771d61010e00280e5001e385402d919522aa46a4b934015801a3a7c00281071d4607740858eb501ca033c0078e1500b61f548aa86db007e01d475783db138d002e0068e9f000a03940078e151d5a07940218eab020e3a8c0bb800b0b623a9a005c00d1d3e003c70a800500863aac0838ea302ee005475680e5229e3a9401e90f900da002c8054043800a03940068e9f1d5a0794021805f04b63a9a02fc015001a3a7c75681e5001e385402d800501ca010c3ea86db00be3abc0308037007a3a94035c225000a033406480c7001e38540038271006a3c4c1bf8eb304ee3ac48a68eb880c3003474f8ead03ca003c70a805b000a0394021918a80bf003c70a803f00bd010e00a8ead001a3a7c00280c9001e3854003808f012200040058ea91d66010c75282272e9a3abc02f86db0dfa05f495e405f800a03940078e15000e01fc039806d26b601aa021cead001e38540068e9f02fa003c70a800b001a3a7c0f2800501ca0c740214015802a3ab2021c15522ca478a00ac015011a3a84003807f038100560068e9f03ca003c70a8319002a1c047554041844a407a00ac00501ca003c70a805b001a3a7c0f2919522fe0c64003807f020e3a8c8f39038801b001407280c9018e003c70a800700fe05b40b3816f04ae003475880151d560104753832b06620ca475680431d4a089480f92c91d5d010e0b7800f02b63852020c0151d560afc0078e15001a3ac4003807f02da059c12b816f0632001407292c92656097477c805f1d5e0f6c8b680bd1d724d6c36d90771d4500560068eb1000e01fc0b6816704ae05bc18c800501ca003c70a810b1d6a0f6c00a8ead06563a9c03a86db22da519200ac00d1d62001c03f816d02ce095c18c80151d4e0014072800f1c2a0b2c0838ea303be042c75a83db0461005600281071d46077c0068eb1001e38540858eb507b6001c03f816d02ce05bc072805b20763acc86a87730dbe3aec86b8f2a801b001c03f816d02ce095c0b78005019e003c70a800d01b6498c00a810d0ef63e6a00ac00700fe059c0b7816d000a039406780c9001e3854085903f1d5642f482282c10ac61a440308ea6801b001c03f8167000a003c006935b03610036003807f02ce00140078015001a3aaa00ac00f08ca001c03f8167000a0b94109810c801b041c0d8400580863ac422f80431d620104753800d002a3a7c0f28ead00fe01a49a98ea9000a1b6c8b6943e802b00540208ea7057e001c03f816d0632411c002c0051d6a010c758800f1c2a01cc674400d800a3ad403880431d6201a400a80411d4e0afc0078e1520ba01fc0548ea901723abc01f83e700e647c436d8091001a45b4759825f08b24d4c18d8eac8173010c758837f00863ac41e68043202d02a60388015008216447534073807e0f9c806400580e2010c7588069002a010475382bf20ba01fc229800500de0a5c07182dd1d523b4c00280431d6201a4229807f00de0a5c07182e3017100160398eb31d76010c758845300fe01a400280b926a63aa42f180411d4e088c0388015057e001c9fa872d0e6a45ec3c687790542182c318848b0842101428481b7023d00160398eb30122010c758845300e201a400a80411d4e0afc82e807f1da610e4038801500823a9c15f800f1c2a417402d800700fe45dc8b9800506320c8c8aa80a91d3d02e6756845300fe077c75190cd0a923f6c29a407380863e82038c0431d6201c475d844d1f3501c60388e9f0182010c758801520ba003c93b8eaf00e63ad47bb801080e7003c70a80c1002a010475383e701d901c6003807f00e5010e003807f00860304038807382ce095c0b64043800e01fc02183190782010c02083dc808701cc0218eb5001e385400a905d00823a9c15f805f00de3aec99583d51d5e097439a877901ce02e4b958eb308a23b0c0a885df254902e60b7800700fe053c05c40e780823a9c0218eb5001e385400a82bf04ba1cd43bc807320ba017c0378ebb26560f5475783df1d6e4abc75285171d461154866839f26e1036e0cd816680e7) (ReplayFast.packedGroup 6 0xd20bbc89102ee3b242148fee8c2b13442718ba88c27047477a460d83da1532305cef512ce161a304c68b1111181e10a810c8beb13cc26d8a868be71aac3588d068bdf42746ef8dc1099a368a2f3d0b104a60cd22e5c4d11fd5171e04b94768b8b0c847f245c380c6012472742af80023e441578f928b8302a409b89fa8b6316c42e08a4509a228e22e0c4d309d632322d8ca3718e6137c63f45af9ef600022d3cbe9067a28b22cfce230d89166e085848c8b2f2d5c5af84e316a116461ce951b01b516360e1943b0979161633786730b55152621e9425086d150e05c947c8a771744326453188264b2a28dc17b0b65146671486712625145e300946889eb176435144d9a7464ec2262c1ff09ca5c4a23bc5d1279911d627284e113d911ce3b487a7276111c6236864083b7138c2a8950f0182076c2b780f888cf174419542d98b760b620ddc01b0375116618a8ade88a32b740978a48889f27fc4e4812f1615113614888b0889700c4010814688930a443914447aa3215641d2969b05e5111631292ca888706d424a843996220efa0ccc1b503310b7e03782df05d9109656381371879103e572813719b910368828966880f101c0978e84880f29f409b89fc80eb01d454f4405a4ca203a201c7f10f9a0e5423484e12a1e150c0e888de8803161c05d838e87f711fc32943df95c204dc66c43dd84663cea1e4c4b1078f4e8c10443c5a7460c5a0f8c1f125e90f0ea748de6878304843b843b7892e131a1cfc67f0cf6323a1c5c33f18ad0e26b38868519710e1e09d813d00690e160af89ee86fb133c413437b8b923e321bcc3d911190dde2078f3c86b7085c76a432d8ce20cb2195c32b1fb5095e085825686b315844fc41698aca05a21abc30f2d590d562dc8bb886a71ab4b2b43318c325c92196c49f2db90cae70c965881df03bc96a432584463f9a191c33f2d090bfe87192a908790bce02a913485a70b4c9b542f1827e050c02b933485df08341ba42ed8cda516a036c06d199a0f7c1eb83d11d1501b603682ed07d60f8c74842eda0fa0fc4743406d80da41fa175c39d09c638da0a8c4e302a10b663eb92e90fba195c4ba42d189da56343e687cf0fb62054a6f897482a3125441195650f8a054428642cfac1e03e2166c53d228e1432165c7f108de4c1a164c64d0c96453c163d2a90b590b1630b92c6857f4ba434e865d13b10af624894a500dd01c60f68070857709b411b42b3ad6e4a3425e42ad89fa432a150c35122b50a7e1db869c853b06d49f1429b8ab24c4a141c0b9076509f609886d880a710f4029922c84f7126c05c966684ef0e444834275874e5602139c3912b0109ae293852522321b0c30e821906e901b6036908a84cf172c9db425f8cea0c340e096ec84bb0ebc1da80530879096e2b993c1041109666e981b5165d095e22b909684ab14a429580e28487028c85482b88483188496542319b1213ac545422d8ffe18ea111c22309b629c2111c22309be13ac68c422394aa134452b42219d06194a10fc4d91506347453a84dd1afd087696c8ef48283015c25c814084130c2418b420787fa338c2f341ef86a22fda0f5c6b1061620220f2d5990ae507862a7865727a217e20eec0150ce24c520edc8070d6642d43ef8759094e0c5a0ecc4e50266076409992aa83b3199c987400d801a16aa0e4c4cd2a1106f62dc85b71ab506deb278d23072e35820d4c4d52411069624c84131c8a1302009c55b002a02ec48c822700a2004a0ccd13b032320cc3b387bf2cc60d2a0bfce8b084a3a220bbc8911fd105c60b88177171d05ee1c483cc82ef2e240b8839516fd05c6a248b8882d703ec05941658d621fc20aec6032c75056e30892c682b30664199415588a210620a8c4232411053e3eb865d0ae105360d283328273084c8a04129a61244f2093c5b30b5e18042da90a2824700f42dd90ac823f00cc15282ab05ba509a088c413253d043e2e7971681f3138c97440858096021207ac1f91fb503c6236863a81db184436240e989365bca073c6150c25036e1ce857081870ea426040c18cb2195498740bf9ed62ffa05ec131261d02e60188021027d02a6099812f160d01fe04c845b26d100160028f1b1dfa0ab478a4075825e2cb2039c0731e92061c723407382ea05f47194071a1de14d2037c66d0cea0cda036cccd07ce3a4a035c09f13a50186184823f1ce60a64a3781cf062d017e051931e80b708e4ab340438c022422020c2990e8d00fe2689508807b16ec2bb403783f214d200ac4130bf9004e05780cd01fe443c1534011886e477421f400f8d5e4f92006c6730cd60cd2005d42303020644a27400781e603d2002c00520e20ac4825400585660abc8214003881a4b2a000c00d1d3e000c7d18003063200547538001000a001c8a78ea50f0a3aa417d975a800f000c18c80151d4e003474f800f1c2a004475181770002030c00280e51d56043416182bd00163aec7548eb100de1ce42da85a31d664b249998fba8007003474f800f1c2a0044751817700020014072800700063aac08682c30582002c75d8ead1d6201bc1f0814d00e9000e00a8ea70002001406480c7001e385400380131d5a00dc754878505923a9475d914f044a09cc2d18325000500de0098ead002a3a9c0068e9f001e38540088ea302ee00140728007045a4bf47509219006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce2252c5b5065510ae21584a528ce2dd2252c72908561d242528d1b2cd634ecab990e6894b1d24394842b0e8a1d2c34a84a48e971d24394842b1a4255bc24a833b1e664e023a4c72908561d143a48d1e8e8b331c6628cbd19821a56ab987ba885710ac6868cbb1a121a540da8ae68d2b0cec9f2442b8e5210ac68d8cbd1a42347c252c3fd263a0a645fd442b8e520cec2528749085634f46a98d570f7615441fe8495073a4e04aed931d0d2a495a215c729094a1d241ce87450e5212943a4839d06761d2c37083fd100e36f43ca842a8e9712541ce90e7073a0cec6aa8d83270110ae319842a8e9334e46a5849529ee576a252ccc7198a33046648ccb092a16dc25296328e8b34fc14a8d3a8e731294ab2473589a232fa399ce3f217e0902398c1b501460752117c6870cee1884a7d912b28ce08ba397c0a3036a4efa394c241217e396c2b0862121625352393c5610c4217fa392c3ad1b56130205ac0b5112a013c260471d816a225402880ba8e1b3494b368d4e8df708fc52e45a1801616822ecceed1a49167e14880428677231435886af19820cec2908cc286771ac43568cc7118a0cec2cf8ccb02b61b622cfc00b0d622314386833b8b3e23143588661197e0cec3438bed15ba07fc52488890d4632f409b933f0f5a1d6418b823f16c61764662433b8d62231419d8ccb0df60d8436c46fb8d6223143568cc70d5e330439286378d8a19ac71245e98dae57ac31e433b8d62332446286ad198e32ec19d86370c42231435890290bd230e231bc8c50d0e44ac30094a328ea1f4436b957301e10cee35888c506c230e436085e929461ac44628361187217a465f86c30d8232ec664865f0caa51d43e787b3222e131c52483bb111232f4a5d833a8bd31ac419f8cca8b3f002c38e86af0d62330446286ad198e17a466586870a5224bc290852b198618dc2cd87272256167c3148e0701c61bec07e91388e4f002c358970f06e203f470391390df518de31b87258d6223143568621198d18de35786b119822314290871d19921ab466385e9199644ac1b78e051c1218dc7038531090d1c7600586b1118a17a4665870d925e043a2f4c8c50d1a002c35886ad198e23143578cc10e1a32fc49780ed0a520d9488c85e90b6a23fa386c6b119921c7466285b70e191c7635886ad198e231438e85b525da24ac8718e3e8e3b1ac4386c5e9197d1b6619f8c388bd31abc3588cc1118a19542908cc309ae123a252ccbf09a232f219dc6b1198a14e42528cbb0df6121c1d7839d1c2106b652d852114c905fe35790b881af0e8425d4067a99e16f49ae88bc80cb0d045e5402782164802011d18102cd00660bf8e1a8017002c344833b00161ca401180190d461a9427b814501ae009c468884328ce002a013c0190676002c394802309ee05140338065004e152c4498731076a17641b7833320c5036609f84bc81af002ca3388b881930f54835406989da2b7a005c00b0032008c397813f0bd2032400c80230e5e04fc0338065109e4e7c176973b00d2132c25e870c80d3019c0328333069e1cbc03486910b665b0c30085b510f9032600c80230e5e04fc39788790016019c03288d106e20cccba140638caa197c36c402589264c3a005c00b004a57c446b871d00ca018c06481a7067e22d41b794ac8193068439240258016019c031828d01b1002e0d6800b0e4e032400c8023027e019c031802511a2210c4b182868193035c064854b04351c9e0058725042e0cea392c06500c6069ca00833a81b31ccc46b400b80ca018c011801901b21c7409f800b10f1036606c871d8e3a0cea06cc0d90192019c03280630046006409f87250e66224c0058287015e212442f88592206139c15747258046006409f8735124906b60338063035a0cec392873511ae0a34143806306b6019c03295d90e4e0bb4260473580c60d6c03380650e660a34143872709820bb44274727804a1c9a392c1ad0676008c00c8725027d1cce1a08842835b5cdc03280630e661cd427f81ac8e6b1ccc034806700ca018c283800b1086216414682871dde01b2399c06500c61ccc39a88590a06002a39ac73300d2019c03280630e7201b400587fd0e6a210a39cc7330a051cd677782868e6701940318217034d1cc603480631c5a3e747cc83d51c651cbe19d821700ca018c38e9401034d1cb61ea90348e5753642b8472989fa1c72392c4f90e3b01940318217035d1c36386886509a2217a38dc50908311c661c893348adb15b49c0470d89d6137c4bb470b89f212ea18dc31d06363f522e2c5c520c91c262b0862129a91c1e19f8ac88e0b1f643f187650e861d640304703872e24521bcc3791d36270484647019836136c60046ff9a963dac6014379a7e60de474a46fb8df632ec2368cc88df711a42378cd08def0e9c73146f5ad3612dc17946f38abe08942c143b9877259f20edc13703b51b7e36f8f628de31bc40e781cd1ee51bc600081cb1de51bbe68185b919951bb637285bb0b6e1bae19f8c5c8dcb53a42de86e3867e3162370d5a51bca53ac6f646df9dca07440e58ece8dbb1b74b3c944d17911b765e9944b17091b6e05180008da70f4c44346cfa112423c1e790928d9b245c09b83c4871b145422d838c8d93375cae58db68d4f06d4b25439f87fa55c2170c67d073d09c617082708cdf19dc24fc4a1093e) (q (ReplayFast.packedGroup 6 0x1d0c26284590c662bac0308d2e8c674cfc09b955f15e515b619d8c0517fa2f642a884930616591a262c52908b213141c893d8898b104caee910e88b32afca558bfc8777014c290833b1a821f5c3d388a486a7519c5be41e7836e0cec2ec81e71a123474b0f90cf045f132c90441e78bb206dc19d8353219e3e5426585b503ce342c249950d15cd079eab187b103ce34c424995092c661ea46a987df01b6153c9ba83bb08b208ba0f3d5630f9a1ec434384c503ce34ac3d484930fbe58cc06d8d430a9e4dd431083bb28ce44ac7288459871a09021a9c33b1a9a34446a08d2d08da133490441e7aa1251d469541b783b2014c19d81e7036e11646928d570a42351ca5c8d3309261fc49c087cd072214f4232910f1aaa302414c938f0c0218cc963874d06a511660f381d900a60cec22c8d230a4236c469884930cfa1c1c62e868f06c21ca436e856d04d25342394c33b25d11c1e33e8493061615b4b3b445983ce0cec2db85d929721164b3b8d1888b316dc19d92e90cb2116498746fb882609020dbc1e7036e348c6848d250bb23474a5c846d0b6e0cec97493990cfe18049638c50836f0ebc2ec8487036e345c6ab870d1a8e11b427f94b9210906de2ec81e706761bec0db8db10dff1f5c3ee87a729c11beea5c85b706764ba43eb86570cfa1f7406d8d0a8bb31484029444386761f5c97487dd0cae19fc06d8c4e83cf014c68f852103ce353c19d87d70f661a3419f8c5906c234b4249867d098e4ba41dd85b51e8e1b720ecc44303b113161ce932708eb1f34a3a4443a8ce2d8a0eccccb03b20cfc1628c3885d70e7417586570cb24f2c2b841d9999632f421586fe817f558ca484053801602fc02981d90886022408744438016056c9db8361258e58e430f86430c8a0dd496d8c1c83b3014c0ec8d250016254c1a0833f14aa314423a8b7683b302fc02981d92972132c23f826b8a9a085c19241d980a607644ab832b0ba22dea0ecc4430bb2014c221826b092a131439a800b06762afc4478aef047e076438386fb12d20bf455444c592ba1312135c44304d634e469f8bff15da08fc09b82090eae1eac4518d2884d7110c13585d99a9e30242ec823f0ee509ae05f805304d60cfc19d83c7159109ae0058ff704d64b1a262c00b06820cfc52e8c5916fe11d617e896888870cec6608add078f1254a8642cd86820cfc51941e7a9263502098c5612e09014e029813103cb519c5bb413180a61a1c0988d3d199235340f286a503ce132c6988c5d0d0a2bd40da8443063a4f6a0f2ccc9180e29841848133047e0c5c3ab87ab28da34c2098c053017e079409881e7059a0f1a0f3cf950d0e427c1b092c719060374065853303ce5d82166c475092a3e542da87490ec20b3223ac49506761ca2098c05302620f1ea338b7a826302fc02981e50ece125486784cb078e1bec23a84c51eba04c460087ad061208fca9543c78016433c2658f950d0e050c37d83c706c24b1cb1c85270a8e15141ba938305ae4e54071889b01fa008c2b084088df728844f686fb026e1dce26c8208878f125419e8bd9047e04cc1e3956c8ecf34e452e849515e206d486784cb2ada4f843d1476182fe0fdc12047498e6a2b22166c30b06760a7455f835315e50796343833b198a33045f6849503ca2924352909f0996330c40688232aca1ef43e983910599079611f8133219e3e5426585b52ada1ea43d687df0eb207923a2c5b52abd11d619d8aef08ea27b4099930e8e6b0cec14e405380a6346c65e8d231a3e34942db833b17f608fc57487d7053a1f74331857280a702fc02987451a7e332c39a8d4e8e8b1b7414b85b508561d142db86eb00161a341b092c71e8e1d4497d862121fa49dc87881f708f210da3a2c33b1a721254394c29d15e110ae66285b71991014e215872900a634fc39ac495181208fc57b85d9036a1cd21a9c55106a63dac85a86011f59014e05f842b0e52014c69e8495180e2bd411f81b5026e1cd628794b50411014e19d805317fe08fc57687d7026e446c10440538676125440386d70e6a0d84963860102fe4e6431e83f708ca0b941ba8053086d1cd619d86b30eb2201c3ef833f09532f6411f93d915be12a4104472999961bfe37f867d197d1bfe19d873525d110ae6a7842b0cfa34b234acc5d0b6e317a327c26906b110ae19d872925d10e7e2e793b6817f02fc717842a817f10ac05f8d0d1a2e32ec6848d11092a185c3a592c71a26313c2a8867f133a2b9a0a8c5610e8a1c8205fc42b075e1a5437f868d0c2e3f6c963834f06c61d24b1381511a76315418580be82a33f6c1a78617258e05446908c5106161d820a8c49502a235541fe850d0f861fb41cf4151892a0e747ed836306ca185c963833b0ece16d414b82a902a20ff42a8850d20ea1f0414c8bd9061619fc3fb415180160cec5c082fd0c9e05449728d428ecf002c7ed836306ca185c96387bb12be316c33f82eb1a86149497291190c9e17445c047498ac21c8471090bf0e9210623b0cf6b17f51d361858c5e8dff1d2c30b8fdb258e0d3c62c830b0dfd1d2e308815b0d1a15843908fdb106a42fc1b1874980663b1a1cfd3a718110d1e2a883fd092a0e741cf950927ae1ea41a392e28e8b1ccc85f838d0ba2394239cc00b0c22192c47f8ff90bee4a5c33580ec8e5313446964695998a332c6608cbd073a) (ReplayFast.packedGroup 6 0x318462c8c3915921e7462b856f190a2d3417e83090676066462a849917b255fca4c85510b6a4f3c62d4199867606641a7837503f64e5a2b7cac91872318419d8c51290e04dca4c87d72a1e446c2b782088f3b12a462c8c39159200fc63087e90f3a085c2a18b4d18aa0bf4af781988fd3314419d8309026e2f6411f92aa83a7085c988400983a600240ea44a9807e0cec25487e79ab6317c66586d9901a0d4485088048a8712642a144a989520cfc3f34543842e13e42c6854d0a3a205c2099500895312a419f803f18c2150c1a7879d0db21b8e64294988db3317419d821709f215341ba846505ca4cb2202c1b50809057614c815c8d2b5d6cb6d44a9807e1fa4b0186d90dc60cfc19d8c5d0d2a1acc40387590fbe12a23f4cd5b1aae317c66587e90ede1d1c1488e670c02180c4588d548fd30cec35947e78d2a31620dec03f1aa206f46ac454398c253c4629434d8c461894071403f80a60b1401f41118a86586201fc05302220d3401f47cf98722f645648c5518a6313c62d8773861218f614c863c869b1a1ca9b974708510aae9b982aa82231f3c6a7896500a600fc6658c0915ee1dcc1a681111aaa1f962a88705094a15ca088caf71996056c0888c5f1a7e06d469984971fb60d3c21c47e3860244ba1a6cccb15ee302468b834d0f8a35521a6c3090146154414c82b70faa1cec1a687eb036606d42f68d3f07ee4e823eac5510ed21dac3ee87410fda15d4a3784270bd91f4619e8a628f9f014c162805301120cfc2338b4c8f8b1844346856121c21c823e1c2990fdd1eee294852b03b21be23cdc78706e918f61fe8497036a449428945e98a0a4ca20d6c2992c7505460a880ec80a700fc0299747035a519c50341ad867a06b401f80532e8e353457a8a6118ba04bc96393b70b6a3324603823f04b615443cd41ad8f7600fc02997470d6a1f0c2f487c5226e0d8496393b7099658e430085b506761acc40387590dae18f4172837503f643649cb81ad1986300409787c9847e08223e2d7471466315c19d88230fa6433c265913e8bd30cec5778ac9226e0d8496393b7099618042da8add272e51c40fd85e88f8700fc029974706762bc452e8c591a8207fc89b84cb272d1eee01f877f00a51e860da8c388f3f0bec17a80e28f0b0d8496380b706e9014e0298d570dd6014c57a878506761acc3ac8743101a1d949638cc9180e01843cdc6211aa5014e3c2833b0d661d643a1880d0eca014c57b8ccb181201846aa87918c421584120868d21c1014e19f803f0f0a1e4402985b70676201c36b879b06c24b1c300846329860b9417783750426085c3cf87a125f6038a3d0c02b00364ebc47389572712094480389508f3f24bc5f680e32abe18a4663479b8b6e0cec40387df0d661d6461c8bd9047e4f641048adf072204acae340538b6e0cfc56492c7157e557c02947918f0a0cec3c886b30eb21e6c531812f0ee60824665479b86761acc3ac8743101a1d9419f879d0f364b1c1a08a2100c2188452f479d868228ca3cdc34114911e4657b834113d91e166a787850676208c3e9895d067e31645bf8361258e118c3c882fb05ea038c3ccc1f70ea11e461ba81fb042e350429f878f89ae34b23c6c0c300691e2e06184428b1716542c58e4c8853281c19e8b4c884705dc0be80198032387c21184291c391e261a08a068f0f0d8404485d88f0b353c3c1c34114b91e0626f8d0a8eff13dc867477d847e2cda3bdc44306711de61fb92ca8eef0a2c94782888eeb0a2c144804d251d10ae2158cca82f73cfc0bd40e98ce203a228dc6710cea146a3b9c23f18111d9e29281d88deb03f4059400b80161bd22e3c00b0b8d19be005866e893f002c24f42f380160bca169c00b05a50e1e0058386888f002c223438580160e1212fc00b04bd095600582548443002c11047618016551a03fc00b00fd1d5e0059436821f002c08740e78016039a3a6c00b23051d26005974c816f002c05b47458016437239ac00b2d651ca600593008e0f002c72e46f9801625a2334c00b1c4d18ce00586f88c3b002c73e45d980165c3a084c00b021115b60059720898b002c30e447980163c4a22cc00b08f1110e00596a08777002c982435380164b920f3c00b25a10796005927083b7002c90b41d9801644620e4c00b21bd038e00580e2806b002c01a41b78016426a07cc39d14a5014e3108af2807f06dc71781b700a6072402981b7007e044429081d903ca03e46998d471aaa2bdc09b933f0f521e8c3d687410eca1d640308c0881f30cec1a981db0cfa03e40f341db86762bac697830903b50d4e19d8d2b1a86124c33e855106123c1c33487ab11450796029852103c9079e1a981e71a5e2ff43a2832a86a7256c19585d116f903e614b80f883cf0cec33e84a501f1044630884130222389411a866b05b603b201fc1b700a600fc0e4c5211a4a254c19d8d19297219f425292e8807f17640e481b703b20794162803e83cb52e419d8d2d09264fec98741c9875e06dc02986111ff2056c29094b909fe07240f381e51a2e1c346048af701463c920f3d4552b2a02ca0f2c4a5088507260ad86e31a9d00fe19d87d70f4e15b401f81c90616243c7ed41c9989e315c0e48c52807f344c6aa803f1a5d06de0db81e500a606dc0f3852103b20cec7ca85b507760d4c3eb880d0d66446c3ee87a70eca))) (q (ReplayFast.packedGroup 6 0x5d5c30089d8837f5d5c30d86192a32560402c81bf220a3cea0dfc5b52b060a5c44881bf0c9d276614b81990cd256041c884e72a3208e4212c00d067e10920dfc49f037e14724e6c4e7139110966808425188e274c56a4425884a273455e89d386121b324e6c2992702198c97b4425884a543a4e4c1992b020e4414b8669001a0cfc6808aa7138f04dca8749c18b7a16ec00694e88333066400686ec932b136c2738d80833326240069593131206644c2834f001a0cfc4ca44a5852e12924d7c693095126860068b58932b2f9465395e71889262600689878d2616ec2544985852e16d417e86530c9a0dd4177861c8333003434981990b7656424a7c559129d22d62be88b493031ac43568bf48c9f0a5c2da864e86d30da47e7497786fe16024bac90924de189c20c437f8ab23f441bf95c286cf0d9c30f9028924b0e944924943852e16d42c48943097525ae0a681a69287126c24ec49d12c100364a1800d0b6a1a44462c2691fa2156446296f292d323144b049638d561ab46f74961848e091401a494f852e16d4b78894e91af06dc46b495b86ba0cca4a9c19505d9209e06e80cb0605185630a8826929f570c13689250b01250e00685590d2216d44a1914b2b8609b4b124943801a15649d949258ab20eb4418490fae12571246bc3872e29234e35687f085ef0bdc07148d189c613446b248cf8d623372466c35f104123161bf8580917316049458582916b12cc33b4891852e16d444848a5810a447c2c44893874e4cdc7144891806a1ca4446c3a30b010eee2c483a30775217e23d86528fff5bc41d386f70b02157e2af838688f7120c23d80e28f731214329478999c2137c52647638ffe39fc6c0467393ee29ac0518a2a8c9f1d8407184830ca516a62dd803e865b46d43df954284df0bf414b85b50ca64c8422b87b8846b1ac432741938d8e0ccc0c984bc8213116c43e4053846a17ea006c053052e16d4348832d0f12217c006848508fa085c3fb80e306be0584bb096e510ea191c2d484f90ec642f422581a6801b217c02982c50f120cb434882970b6a2194680800d0c02191c30d9761021219cc1ba867b069e4662006c05310be00341ae835f04dd21d60d581af00924312137c2970b6a076c326400d80a616d443a869110be1e243498297001a09bc446848909061934071820d02c25b942d484ff131206ba43ac053058a16d434888651a020cb4448834f0ce619ec43a8601233121d6448835f00a60a5c2da888d10e9224642f8789065a014c14b888d1122191c30d83752ec20422448c6910b6a12242418879041a0584b72806f0b52221c93190e322a610fa244c48923ea042c1ba488d88aa217a441c4f92385217e2da805311060b14680832d10be19ca443c1a71266130243ec4991c8921e614b85b503b239ec071487583b21932432c7232162246a42fc7f1106655047254859819658b23c4c32d00ca16ec3c441638d220cd419b826f02c638f2032c69300ca284a427c4990ced21261368e4c908701242604831836e1cd2006c691001920b6b9a883290570e448834827972e135c5cd482182c20cca1a3c67d068d207e26d84f31419202640484bd09760e841c34809893606dc1c383a909851f9e2b287e68ff314d40f9851c8fcf19c42b1838709791ee624280e28d2f34b42688d1e8ce72e1c2dd8bcc8b5b083c0d745ab8f7212f22c2c2970b6a11fc1109310865b0cb4029433989e634d2118c23109a2137c53f432d84d21a442da82fd07f23d9c02583390b6a0bf47b383f9009609a434882970fde0cb4bb0807d0eae0d7458780e2885716ac2d6856324d50f2e24c869686730944017830d25010cb61348691052e16d419a8f470666161423081610c36038c3b0807d1ecd082e32d8dc2837b118c963405380a616dc2dd803f1b861a4c36e82691a6206f42da842b0d2205948ad8833069e1f9ca34405380a619cc1e58693052e16d410b87f7041614941b083750a4e1b7417d80e28417014c1e5821719ee16d43fb86911b6e2c8c3498de90dba353413484db0fde082c1968dcb036a0ce440491bc865b0cb479d420ba1c616b422e820a817b124c05e40538b7a014c3fc481d85f60dd23fcc5bd1a5a1a4c3fc86dc8fef0d7413787f706e91fe62de87f90f0520263008584900b0d0453b47ff89be134453b47f98b7a1a4c19d8af108561fe469c87fd892e0a723fcc3cb0d2209a43f785b5065a3cec87185ad1e8e147c171820a8673125c19a8339069e052c41e47f78d220b5416b800c8fdf0c3cb7c462d84da5b0a315c62d0c56038a3f4c34115091f9e300800c8d2f55ec929464f8d5a33d21e5c3cb0b7a1a4c34b87e687971a4c36e8cf70c9e16d43f487ef079619ce1a08a9687971a4c36e82690d220a5c03d83cb0ce65be43ab43cb8d261b7413486910b6a16acb6196f32e0e0f2c29a47ef84d21a442da83611e8e1d4436390f12586438c28e47e984d21ac46f18f6705160b9411c96c7185d1b260af80348c9f1a4c3f3864f0b7a1a5e21586970379193e34986910b6a158436e82690b56188c30096c30c9e37a46a687e721c60f34364837f08ca11a421b8d708d2f1a5c34d81652e950f162498137078a12b23f3cd410b7a375a3cec33f290d15be236890684fb13ac13e44a9807e0cec0cc87e683230d4440281b50321066619f84a9007e) (q (ReplayFast.packedGroup 6 0x438cae085fe96f702ec23c926e91cf05c44734b6da1c6164c9854a21944231a2083c1072e050b7616e82a492bf17e42fd80990b41255e844908507e63a324a8c057076924be10c84c491cf40cc8158f2724fa3a3a447c95f12a224bc473888f1dc2255a064cd831b7e527c6d0403b8076032210dc0cd01ba086a229c4530b350ee67368e71079e39aa064c0c91cf10de61dc93ec819339d41e78e76807700ec1f383db20d100ee064906c807300ec01c800083033a640c08e4684df09bc1bc4b6387ce0f547f64b4396860f9c1f98f2696873cc41f68f22965f286426e8bb0963b042c9184b0f8532305a583c4691af12bce0fc803701c20daa578c6b1261d2bbe235839508612bb61cc96352951255640387df073215c4331938090b71ab457440ff92aa21a426d885a80a339841d3904929de014405780cf01fe107c8884a8589e6136c54243818932294c1c0851c95d303049744ae78cfa135c9744ae58a9e5322570c3912a512b7611c82b695ab3b347309313027604f439448158b9a16023edc813102a1f6c0a74acd8ae2198c25740bf89a202fa563c5c90c9927262ac89c894f7357c26b8d5c932b361426d8d228d2f265434b4a698c0622f2529c4992d7127c609584c293db29a426d8a528b8327c426d89ec8b1349042c440a98b8202a453d4abf807e349a271c49109810bae27182ea871319f41c443b78d020eda168c5bb05a1239626b88e4957b11fc220488d807e35421e0c55d11190c9e19383c0950f126cb334a838676303a14ec6b1053929de35692f6859f138c16741298d6204a253ac6af0351097e187825e94e31ab49c74149ac420522535c5cd0c310e4e1c985530ae1299e147858f050d296e2e6961490571e944154a578cda146a526c4e709b631ca084c87d0212106a524c399072e299a515c677243612dcb8e4a218732318a4ffd6d9051127e64fc8d3509a2349a4fcc4db09ce362213ec1110d62195432f86ad15c2336413e8a4e93df340429089bc93031ac435689811bfa2b840518cce93d71ab448e82c893b70d0451a49d98d621ab462349cd8c0651a24e4c68d0cdd07d6a5881f5035d172e2e58d8509d62a1a3e1c7c309c613c451b49c182564c92451c1371145268610b81b0930b16dcac94959867e2b5a4a1c67d0cfe321a469c1b1022e06ba43cc30718911f3e22b862e8dd3028c0da93568307060c3748ee71fe91f0e51e84eb18ed193e8a48588865b278c51a42c98d561ab465941bf86161f0a0ccc6011c95044619f85b5037e04440068693033212a430c833b18b62f6462e8ac9189e234c41188330e2a1e5c1648c572ba6318429087ce8593028c19d846d1fc2241c1fb83fd0722315499284990a3a04ac0d981d4833316d40068111033206fc30c95810722546411c833f06762f645648c4f048654bc48341118d36044212cc2591a09044608885bd0592193c19681bf001a111c006888309f21154a2a848b019a042c08282a906b604ec19f829717ce2d7477d8943048a18ca327c5b5037e0b2430cc5592de909de2348276888f0cfc1a08a42865b04442de85850b6a0b240df85592dea0cb41f483ef09da30a46b6890716390cb608885b5059206fc2ac96f50b7a00342c287f10f9a0cfc650958d18d90b2608889c084df3d949f78e8707ca3a42088c32d0c9e54640df95810b6a1564b7a800d0592186430d95d712b2044413782fd0ca6121443c8211067e111a2d1c29901463c3a223c5b50ab25bd414b8669001a111c6478c9b189a31c456d8beb0ee632ca223d5810b6a0bf4329921d075a0a5cac181b70c02003433482e106ea0a341a794b30b461ae422388331136234c520426f801a523a088c49902223cec0f9826f25b1256614b8883042e121432381e506e90cb619f832d0c9e06fc2da82970cd200342ac96f5291a22e617e86532d4658acbab8457019a0dac244432d8c9e56041c881bf0b6a1564b7a82970cd20034680832d07de13b4590833f17c6241c633432d867e06fc3279581072216d42ac96f5052e19a4006832d18e2329456d8beb196611a441d432d8b6a06fc2ac96f52a32560414b8669001a0b2430c861b2bae22e419682fd130a194cb15836a865b2d5c5538b5516960cb45a948b989321fe2448c9591065044624c851d0a3e044241dc6ad120d193e19f864e83a713e40e9464f8b76003465389a10d5a0bf42dd800d0fe20d044198a3f130a0d3c00682970b6a0cac3268cad0c0219ec35c4425867e2d320dfc425037e0034b0141bf884a06fc2de800d067e31f22c2c6b10d5a33f2212c69b0b0a066400685b50676193c11c8425072258522c2c5bd037e066400685b50b09199e0a180008b0b15642c2823927d5161619f94cd0b0a1ab4657464f86761acc3ac833f159204dcaac950c8b0b161419f86672a1a2b5a2c2c33f0d9a2b5a212c3152a1d0e2e32f84aa837f00340df96030d360664a8c838b2b025d5c300823907220a5c3348424858f0b1c325438b837e0664a8c8559001a16d48a588b91392132c2718585071506fe0cc95810b6a003414b86692a32193c41d82fd0ca63b0c0df833f112106fea8c85b52b06560402c8297093e06fa448cc75187a2f745668c7b036a5af241dc239174a2d445cf8b3b16ca19ec1a8804105321dac3b7874110760ad435c82e50c021932327c199139a) (ReplayFast.packedGroup 6 0xdd40d89115009a2dea20cc4ff0361049e05d92ed032a106409344f38b8213cc26f8aea8f0327b427987808b175c2c27584e7140d049e3498127099602ec79b840d19fa329c02689a10649049e09380bb25da065420cc55b075a3cdc1d284431a761a44418884f12ae09b42c586231041049eb548419032a156c349951901760e4497696110d222e2c09886250b2a0a942fe83f7024e2d2455d8b9516e61ac4a9444198a42106267ec55b2c2233f4311862520e60a942fe4c41a93232da42dc6af0d6231020f5c54f03d5165e1c88a5a832b5aa40ca833f16a20cfcb548d090b2e2a9c5ad813710b6139c5a64d3d96ee136c5cb459781760e440ca96a91a121a4c19f8b51154e04dc69e95fd0b2e018c1674d3d96a22d3469d84e729322d8269dc525048214848394d2f8d622da2690c33f1a410656b5481951a120cfc5ab8b4b0d622b9c5a94d2196ae13b45a6435390ea07dc1a94195ad5234bc690888309f2085c43a9149032a130a697d48f09f2085c36940878206021c499808309f234ba69cc5270ecd34be09e84c2925f0dd40fc85368c1b084449740e78ca21534306821901cd34a64418eff08aa122c082821709f252c2690d11f235a5cca62ac143015200023d0c5210f420cfc63184e7189d1e8668f833f123a31546288ac9092a1e84aed4d1f89ce136cb0b4d1b994213b462e42c9867e0b2268cc33f18d9345605c81089a271a4cae746298d561abc314833a9a234bd4afb4d0d867e32122fac5f51a62137c530479b86e61e6c143819f097933d61068cf48f370dcc8698286850b0a1403e879a99eb084c67a4ca7a20a584465383b08c5313b46e4438b87161fc220cc0bb0ab658448828cfd0c5210641528b7a9a170fdc300930a9a1316d497681109a0b358c0518c1697f7438c5fd4cfd92124c2c15280e120e531666e28b1319ca064464648b5916a4c92374c29f0dd22cf214fc67d053d25de2ac897692f7301c62c930f25d219f44bd47298e5219ba288c2990a2133de310890899eb3cdc66e4ce98196578a673c16b28aa1532671ca9107fa29b2670cab91726028c5a34cdf99e2336c2668ce499bb18a431380e299ab1ec49ba4ca9861639a253bc2991ed64f2453b4b4199523274a3a8c68817f2d0459c8b3b017e2cf2288c1b50a2133361b192fa95572ad45598aad05d62aaa5d6d75b11612c061488aff87ee49ba557caaf15fe125c5804ba785ca200a5c5cb6d0bb92d9e5df8ae71755255e4ab930a840f15440da8497040d2c366668d6e955f12542498b0c80a34c8c0284a29983e028c6b344f1945213c426b8a24945328a426f8c1a8dd32e9c5578bad17161ba45b34ccf8c2a2f145d884cd174533362668d6697e31abc3588bf0998f104c4954cc58b6a4a840884b0f8b7225521accb0f06b13306280913694971abc3588a4a997f116421e43698d1e0da265ec4e12a1d31664d2898f180e009254ad577095d26661d58586932b5864722470d98b21c32490c5fd0bee18a488148f988d6245247bc73902a22a54335892091e31ac43568cfe8bf730cc8738c3084a742cc12986c48833008400f86290c4e0a9420c85fc8acf17e42fd8567083107ce0f981c491df53bc02791dd015e10dc06794dc91db382c19d8e0d07b637d2474d21b2819168600d85a091c7136c2768998868f26f477d88ef11da23a447b88f911c60d1c47845a1805a0ed4b80411f8b42047c01a4821acde14dc0f2882085c7265426884e71a610b6e17182db0bf1036e35586b10cbe335406d8cdc99771a4ca5c4caf8cf24ba263dc6572a0531262a78c82961f42c472d4a958c2223fc32596d300660552537c6af0d62292c26f8cde92af438c09841518c220542396c8171c91134e35586af1ba905de72f902f07ce1cb206dc39d29b6036a0b9ca6f14fe0bac54a40bd89a602f200cc957003205cc0bb4a5d88c614da52aca9d153e180c55143ddae9e0f723dcc4fb05cd1b868f590c90f7103e652a80f914b91b4eb5294b0857f195415f46cf8ac2111488185fc894f1b842bb44119b422c3c66d43e3900e543c9c087df094d047e08f841087b33b646c98ede87af1aac90943d198924ba2190c3d12b120c8484383d721010f4636786d3210a0f6483f432187c60f44846403b864200ea5facbf5051d316662c8c7b1b391b869b186e0994f105c24f8f3a990717f416e85f698f70e541cc8d7298b30e5c1cc8d6297ff42545ff4c498d564df40318d9e988f018c5744bed97da16f42dd8a96987b205c43e4c398ba21c8c390860f208130160188c04985f16542fc4c298d5e1ac46754c0f8d5e1ac46734c07923e263c4e284cd1349301620b8f3a882310442fe4c038d6233ea600c3fd152126ee2378c6c936f0e5c1cc8d5e87eb30c42dc8c3487e30a3c2cc828687df0fac2cd43d587aa415a1f6c45509150fae07080cf06050fa61f583ed07ea0fa41f78e8a8527079432841cd8372385c1ea829300020fc40e68f5892af26dc4dd8f9687e33db41ea8f6e87d70fb41f883eb07c63a6a1f8ce8f07e2421a1f6c95707da0f941f38e9c87db3a641f6909297ff355c68b846d1a8d1a5630787210d2a1c8a5fdc60f02612fd62ca828697cb5d6c2ca890886430c845b1ce4116c62f925f6ca9f0b722a625f2d4031c852cbe06380d30605207e40f8b2e97730a1413c8f549713)))) (q (q (ReplayFast.packedGroup 6 0x174414782890daa444c0028211069e185c300873700fa02240f247379a26544440542118ba20bf404483750ca6084430e456d8e0e1cdc2928fdb0a4e1e1c04484850ad91cde39b82f906a7523c10b80892cb65264265835323851cdea47821706ea0d3c414965a8e0f0bf429d46e997d6196e19f823f189a32046478adb0c870c241e24283897a16ac14184ba88a315ac228456589323012154c5650551035e24d80d68c53190c4634163861e058a1e3c6af078d17de34082a08beb08fc3ea45cb84260dd2180c73911fe184417c83010c961d3429588f68b831884b14455f873a556a1eec49907ba12aa28dc16519a1144644a8e3101664c94b3744b397f61c82073c37301cd11c66168c1305d63062228c39d072e2afa20ec4ed2b19106679f8f1e87db1a442ac8f37017624941868848875b4ebc24c8734871b139c1ca825887174e6432d433988aa1532169c8bd2c621804b9f42a78cee157c25e42a5a66a4c941c3850484d709ac26f84db14c909ae19c8a8a84b30964409869d0caa583a12cc7a50715065635886ad19b1064e1c685f681ff0964b2040f7a2260a9c01795f28153065407f805d099603dc34981932a3252e413580a9037a209c0d8852e84d71a4c0ca80f700ba03fc1b081bd032652e42658375036243620c9c19501ee017407f95190a424b1c30083610996342434982a50152064c58e826a854b132c285951109e61e042fa80a3137a1acc9cc871708ca11ac2a681fb03ae04bc2288a5f0a22296207fc195015203fa105c279035d06c60d88e4882bf0e9425d40ff81ee017415280ff05ca3424a8c827d0d56082c0af8b8309da2f0a152c2a501fe0654054819380ba132c0ca9519165e2c741f5854d05a60dc40c942a581fe0b9402e80f71a120a9453c82310d5a057c2e582fd0b150a9602e86932972017407f84cb054a0bf41c7c2fb07da470a152c05d099603fca8c8b1d2385057e301880281ff065415580fe82930844baf40ff829201740ca80f702be03fc34995190a3616220a4c195055605220e2c4990b8105260ca80f700ba132c0af976109661a4c0a495190b120eb41d28381038909f613e84d709da34d213ec8211a91082eacf8bc0840b1264688884e838b156407082a91062238c447415f80ba1a4c0af94b92a32065402e84cb01ee04e453c82310b9619ec30183d68273085c2a684550916041409c8435050d057e349805d2972065407b805d0996162c10b854d10ea1154961815f125e0e3c30584012292268202ed5190ab20a9407b81950d265b6415480a9165e0174492858880bb0a94a8c8195041602a458e80f70dea071402e40a98d22081202ed2c70c0233342ac96d90d2254641728d090ad61a4c59783030e0e040c20c81430a0e09f431488030b2616540548c551f063e4471a8fa71f123e7c15883db00b9106620c969b0c1507160ca8691038a08162e6826906fe296a0e2c1950ab2082c2908527038a33340de82a50dea1a44a8c8693165e1c1c880841d0286140c011820528a2279220ed519054a082c666830301ca065429381bd165e440438380f70a4210740e292c706c21bd418c8d090d2605bc9f585890b2a1034199814b03062abc37441838dbe3bac70b95df0305082e15280f72a320b946848d010416201c97494990dae19f46e18d6908e236d2105c0f71a0254641528d0929320b94974867d041635a472b8d348c53050c83c905b1e6a3eac15889be83d307a419945c7ae9e147228dc5590577249407082a8854b0654348855905760a941b092c706ea4fac2c38595075a0ccc3638357204a43ec25e42a5832a546434982ab0b120aec15283ad074a065407b85591a021a4468497610a36110c42785e7038a0aa41c38035036e488228dd49925d219f44d344ab9a2a4c92152c19505560a9215dc19501ee156434882ab05760d84963825306ea07ec0b581ed27d6161c2ca91052e9e0ccc3638f3b204a26f477d9397167e0d8428580228577065415580f72a3234243498d0105760e442c442bba932208c97487ab0cb212ac5d242ab8b9a0fe2154c30d057503863489113055242cc15580e10a350a9668482a489675d8410b84f9110611540ac892f03635d3c99a415989f2220c72491fc824f05641434107842e0a1c21a81a681ef06549768f370176156c09380f7074a0eb422184b3099657942e392b30b925aa43488a2b020e06c22e3c195017603dc093855b074a3cdc1d684430966579426592ed0d265d8439b85c70c521724b5488310e6a2e2c80782bb04da1b1c3008291069e20343b2926716e619ec8cc415982b20dd2410c4db1b691cde24c884f0d1e17060a495f6896706549768693017603dcb5485c90ab60e9479b83ad08862e2c418900f0c42180439a84b304da170401786911456342438e81c70d8e0d3c1b7880b040a2aea2e3c3610d1e4b1c4ba833719d207dc2e345c1832a3cdc05d80f7075a0e9422184992c1903deb548693024e52e407b42a5a9325afa07bc0bb220a5844093855b25da0654349840d0e3a1724348848719fa03dcb6b830306da5b4c06589091cb216543638d11066903de27f80bb0bbe170488f882104360a9477d89bf1f263e9c7c18f9101ee1cda410cf372ebe0dd40869115069a24222e0c55b0d223cdcbb085c104260d342fb96bb026210541e645c18176) (q (ReplayFast.packedGroup 6 0x1408582c505a21aaca4c86b309da1d0c59b8aa90146557ca37844917010b467848b3f171a2f1c55986ab00be5414148872317810956085800504aa0c0416886b1067e2d2a168d4f52bfa1fc4690847484ab042c18080052bfa02a412a82d1007d095608582550b6a1a5408842558216001412a43478d561f5a180c33f169d0b66690949884ab348407c410b817e3334054810b01b60b6412a800d04d20d8496381bd119a049c300862105ca0bec11a88031396038a12ac347017e0b64054810b000a036c0448255060252541c64255999a16d4088856d04aa1cca1c6c7cd060219fc5a042d9817e1a3413582d886b71ac46774347821602fc00280a9007e0cb6276949a86034ba4358833f18890b6608580a92b250afe2da83010221042e05f800501521a4c08584cb057e09a41b081bd066607dca5c872d0a5d0afe08580051a19075e19f8a30831f0cfc4ed410b817e02a42d480bf021627d411f818f17de1ac45738c0c831f02a407b803e8217063c05f8005015233340eb826906c206f4466812705f614bc07193af021625b20ebc9f5067e23d20c7c0bf0d1a09ac4fa823f2be9036e17e86170a7502fe0c7800d01521bb40c7800d000a02a405f80db2b25063e00280bf031e02a46ed8cfb0d622b9c6dd418f800a02a405f9499031e13b43c7418fab0e350205fc2bf0d36001415f827d057e0b6415f8005065a1aac3eb87dd000a12fc15f84cb017e1c0435593d907220e5c99a8d3719861ff46954189831e06240eb432d9a1e136c6b242d989da135c5fe86ab100e1f7c3598759057e132c05f823f27b2540c1c8866513e20c5a15fc2bf0b76003405489ae857f526415f8c1305a708fc4fa42bfa93227d411f8c0b01ef0b641cb82be817f02a405f80f705a6003437242d381ee0014054869307b203dc0549499164e367c0b9c137188d03de054898901ed04e62a782d281ef04e407b417191a229ea09cc005197503de00280f68217526422882590fb62afc34e865505b102fe00280a90d2602fc08583d901b604e2085c10b052a0014349879c8217001405f80db01ef52644fa823f08e1036e17e85b50ada5a8a05fc0bf001a001405486932842036c1a094991535036e05f800d000a0d04a4c8172817f02a406d832d017d036e05880bf800a344c19f87c3293102c62da93cf022100160548693000a003407b816f042e02c406d80bf06c214840f992c70a160b5c18186f50216040c44185dd075e239a05fc0db016203dc10b80a9017e220c22a8171125e209c29b417189f230f444b40bf8162001400680a9017e05c207cd4992ca227d205fc0b1015202fc00240db800a0b1405880f7000a003405480db01f205c65d58ab5179a2e7409b8afa81f302a400280f70162036c05fc00d02e202fc55d8b732ca227e44e98ba4817f1aac33d95ab017d036e10b888309f211f443a816102b2205c29b40b181ee001400680a9105202c406d83610a4e14840f992c7037a142c07c860105ca0bd40718faf068e200c4e543479f5e200c47d896f128a229c39789b081b703dc0548829000a00341a380db0d2e04e6a4c8d75111a0e346cf40db8152001407b8829068e003406d84cb071e04e2058c6f50161036e06d94990cae195433e9503047e30821a3c217110613e422a8353035e0d6c0b08c3d0a6d041e11f80a31ded02c671880b1020d036e97489f50cba0c5406d40f7800a02a407b83470a420d044f28a0d140a283c1b3c49705390d1e032800d2d7e1aac1a08a01141208fc8748397140d03de00287d501ed09ae1b087a081f3086440e40f781ee02a41a080f9154228bc54d823f04d62b7a118c7fd151903e600280f9001a08c4a4c42838ffa289a118c4cb01520a0c33686710cea09a472642078ac20eb207cc0a9000a00341a0820701f21d8ca4c40f9800a003405480f8840f113c53f8231188d03e61a080f9040e113c1188a7f00c6543a103c6ab293256acb4440f7800a02a44188521258e056c30080f700ca0d04a578a0d140a283c504820713c903de002883106ce149c0ad836101ee4b1c29080a90d260bf41fc837502d6151c3068325068d20c605488292d7e1aac032869306822824503881f05b120a614a800490172a14a4c40f9949203e23eac3610d1e1e861348e530ea11d362e1804d26490fe617e83610a4e06f41b383750432151c71e806f05050a5617e85d107f1001614a800501521bb2196c985088d0a56002832d042e1e8414a80a9067e2d3c3a68b50852b001414a8d2906591e8627c888308aa0d4c36947378cf61aac8ad932d0b830d3c172850a865b02a4ac98005088e02a419f8341146a0cb450e823f15be132c6738df910150fc617d82f50a46038a14ac0a9067e0a5463c874d18d10a5619f800501521cdc3ea85c107e224744d787a113d60a5416c8a208b830cfc05485c118c632045ee86ab047e202e8748397135d170619f80a9101631c456d85c117d52086a8995a121d1202eaa489ae8fab31f46368ad717ce17061ce8137047e548c9ec43f18d1a149431085c106ca1e1c144807d07e204c239bc0a9067e0d0451a87370e9b0e344d747398d260cfc2d84737867e28da307c33f188115b603e82fb051d0d4e082848a85130bec17a808901c5001600282118b6a044430787070d2900162b6861b0c2e0d4c2b6860f05fa) (ReplayFast.packedGroup 6 0x140e284cb101200bc2db41c58c1e049c0e28739024e07142b5824b000a003407c92c706c206f437c815b21b214bc6748647183a05848ba806f110d1ce600680f906c206f486c838f0a5d07162b581270eee2d243dd803f168a2cfc39c8b3c824f049c0e28cba824f0034a4c81268dcb084c40e4127838a049c3ce8479801a1d8a093c1c5001a1d8c1b081bd0a561e7c13486e5024d07163c5878d038a11e435a86ab2cca2c846118bf30ffa306a23cc6ab09960034130c23f21d2597418841c58d6a132c994813b093216ac99a81c51c92233413084788f1b15ac3c6879d04f91e363c6827c8f17183c3c5878f0f3b06f4297826911991e3e3c5800d19da1ddc6168ae718411e2e2b5878b0f1b1a3c1b081bd079614ac002879f06ee1c04093826110111e2e0068777185a308457386b117f11dde00682d2824759445c38ba517660e64091476393ea0b4c18a8c211832018c01247398cfa4392091c67d02451cde8c7854889a334f42688e80853f003435d834f2cc20a7a399c5d112351cbe974965f21d11c1622c94b708811b263488443066a0cdc13686c88e030dd40d0819b00de1e2c19b4047808e4a1408284408ddb1dd414588430eed1ba625d895309851b9611c89f48dc70d0450b424f8056006c127465b868221fa320c2690d220dd43a896991325183e00694988b77243ca60843a8b6f12641bb8f8b070e1e322b6d2e913ea0c5403144bf9b4a36146cb86bb0f6e14fa238c6ab0d62103c6ff43c7805e0c34130928086231f5cacd9502845708ac17983111e3d0e3e413837485c70b8c17942db83f20b6c1b542e38066539201ec03d0b7615ac4d7403d867e00f207bccdd1e39039e2098e48807b039c642803d10b627d4974867d2a8900f607b803d05c503de07380f7194a31343588ae7191d0b8e4ec92e90cfa0e3c644403d8df600f2073c0f70ad6039c23882e3135e136c1c7d55f17bd0b8e1c7885b007a0b8c1e3821709f2220c22a8481097e149c04485b6897f00f41c7885b05c60f1c10b84f9262215b21e3d2e90cfa0d0451c42e381ee039c238838f10b615ac4d792e92d0e19f463940e7871e00f407b856b01ce132c1718089097e085c44184550902183c42d8adb189a2fac64d829d047e198ca8140e7807a0f1c04484bf042e13e4441845501ce12042b6860f8a4e16de2db85c1856621d22b6c0f70ad916de29385d90512142a2b6c60f1e0a2faa25fc0f70f22344a1e3c38f01ee1e4456d8c81078e326a1c7c0f7007a12fc1c7856d0b5313e444195011c9115b607b85211a250e3e07b84bf007a15ac1c780f70a421ba22a3c28906e912fe01e84130a42344c6478beb18c2136c32d84f91c91042e27c854c81ef0cfc371833f293200f407b856b0996085c98889af09b6151c08540f781ee12fa2a3c88308ca1cdc64544bfab761aac1a089e9146211d63fe8a3882170cfc085856b05c50b66184823f026e0c5a085c94d1026042c07bc2d9067e03dc2b58475097e52642658e49266a26bc68d83f7072213b44578c9e88eb00f42098475097f1a4ca43949885b30cfc01e856b05b252641c7c4cb06820b8c72489af2a02136c4418a3885b303dc16c803c85c729344d742d9882652642658e4905c61ce41c791c281ef00f425f948f05b211fc07b91c30c02132c85144bf867e12fc2a3856b135e15ac33d86ab100e4ba43ef84ed193e23d49f6454785fa00f429dc5d107f512fe01e84130e4111d672484750996547223ac4990826069479d8391005e31242b840d98a0a0362073c47f01ce4c42238c91d1965102e23f861126fe149c29287e305f2038a085c7f126f608fc5f840f788fe148c7fb87e30ca2152420581d880d31804965403d8ad600f403485b71a3203dc0884069821600f423a833f000a08e46338c6d00d2313a085c10b0b6e00f468c8111067e30e45a7410b807a001411c847108ea00f4002833f18da042c638818f999a440c72d410b831e001411c86ab0cf61fc44008833097e042c3329502897f220c23286410b8244c2085c33f000a08e408592aa88eb00f4002823901ee11c619f8acb18d62f6c61d84518e0a4fb207bc0051872092a01ec987067e001411c89af072e00f43ef80f728e230fa227c30910f1112671c907a87f3234c77a438f88ca1cda0c9c67103250e363558c0285d718041eb42d180fa038a12ac6011161083e051946e81ef136c07b410b959604dc63140f1841e13e4369400581e202a40858255000a2efc5c782eb179211b416886b116d50b46006939905a218049638bcc85d7042c05480f111960954032800505d61aac3578bcd0f762eda175c00d16cd0b465df800d293213b45bf4255821602a4ac880f185a2042c002825501520e340788b39172208fc0348b7481e302a4002810b04aa0b441c6800d01e21ac417584ed06750bae4fa823f166903c600687f101e21f344fa823f28ea2d12078c4cb09da2cdc41187970fe220043eb87dd22362b9c175823f2abe4f64a8183910a9e199418b812b175e03c430084c315562e7cad78f0d00bd0e360068f09171a2f0c5598adf2a0a132c5e0838d1c562f1a1c6c6ab21d20e441ce8b9b266a2da45da87fd17510b4612a82c50216001400680a905a20e3407c84ed16e90e3605480050216095400682c505a20e3407c84ed170d0e3612a800d0152))) (q (ReplayFast.packedGroup 6 0x1fc18c83430eba15ac0a2869104d2233410b8615288a0e4c10585b50fee0b44231842a85a31e7cafc80e2841751142b58269119a1a4430a85f307360b4410584cb096e2554278cd331506355225bc4b70a6d0b4613488cd0d221fbc0e0861506ee147c1e6879f05a2142c977835d03ba1c14317900f28fd0e6e34882690ad61854a2285f30e1a0e6c1688123096f188c41b42d1919a1e7c285828706ba0b421cdc56b0e1a54521c9c5f31b4634944c5898d182e201c2dc823f0fbe56aca81831107260e6c2aa86cb025a2c22228c23f08a10b6687487d7062a1f743d38acc82c7332c60482d915ed01ee17e8295066a01ec128400782c6001a253c4932a19114e6988d59267a2bd221dc6ab119d0fe635882ca87c711bc1c7c6ab2411001e050807f02de0c641a1875f0eb61bf4a3394b9000e0e842f9880d0fae42843d787a707c60e641c743e39a8e34cc6ad86bb267e124c3408f4309910e8613488cd258e0d84372862a871f17cc37f4007a972368c6928d991316263466d846f0b721ac458494bf02ca4e6499681fd0f9a5c7c003438b905a51a21c2d3e906850cd62e88f6685ff1a44134873285e3124cab08024855308fc576428da1c60bfc21f428b87c6197432f93cb0ae9099632e865f067655a42dc872a84c311bcb48424da09a41441ed83b8814315ac13e80a0843305842d640a182c6028403f82f1049a08641b08260843304ec09e86090eae09841ae82690d22586c0958219051609940d186e884cb09a47b38265050d0a2e8ba828a84330e441d0821902450a2e2dd85b321c6114c21d426184d21d44363819704c212ea126c0a10ad609341b081bd04d22334199852f032e1cb2126c0a1027604f434882690eae2334102852c814302840b1c56b028b0bf43488269052a17443f7828d00f609443ab80332de5028603f82f1028a18241c2961b0ad6201c3ef81630472129c1c880a082c71a4413487ef150e058c03d8443006a179c1544163ac361a4413487ef150e0a1c14596d90b6a0aa401a80c30922429c363814b069e058c126414585e205143478361037a09a419a86c728fa233497a851d0a5d051634882690a5a1fbc46681c102890e161b081bd070a14bc86c816112d50e160de83610d1e2a1c994852b0f3e1c02178ce2b0a5a1a441348561119a0812169cbff1bbe2c1c6ab4283847216d4a8242658b6a08e41884261827a0e8425b8443070a1a62126cc2b186e302460f84d5107908662da96f2824715ac09185fa81434c9426987d70f661304261849101d2132c2da8c7b0141058e11f87d70f66201c3ef93d904c2540c1c884cb0cae198c05084c0828b1264afb412391e256aa050c675214e46ec0a5834f0992456c6e2407f8ad601fc0158097003600a404980c701a6048c0b1824d116608649dc8145014200149d68ff700023de41818f7a82c7048c3ea807f0246086432d8693012a034404c8029001a059c0b1851d00de0d3c417834110c5086603f8123275e058e1a08faf10d221b442b87fd1081048e050856b00fe006c0158251000a16842b5801b0056094400281230996470c2328ff7275e3ebc0688099001a15ac0ac8361007e142c26d82e5265a267a091c56b003600ac12880050b424ebc7d7888308ca034404c8159258e18042b5801b005609440028ff7001a0e2c97440f98d561ce2050c0a100fe15ac00d802b04a2168400240a1814201fa060cfaf09ae24f44d587fd113d01fe03f80f90246088a03fc123001a03e4265807f0182132c37c8a6f04c10306060856b04960014091851f266a4ca4724843305e2153410c836f02c501fe1a0812301821f5407c84cb0ad601fc676800d04c2287c512828313cd01fe24c9335265239242d582f1005e094400284330a9a086403f82650f3503e600682d301f2048c37c823f01824b1c1b081bd0a4e2b7c37181d90c1a0dd2169c00d2932048c3ea838e8183048c1fc8ac107f2048c006834105a6288c4df80c10ad90fe6091800d07f21cbc27884cb0682292c130472f87f2048c006834114960b4c97489e7144e287c32c829c87f3048c34983f90d1e0d8429585e923de0cdc187850505e11be61a08a0087f30fe409195e48d3309a4aa943f9801a5264091838f801a0d041698a2e824f34e437c4123824e0e3c1fc85a909a20e3c1fc856b024e092c00285a9042e0034349949902464b1c1b081bd0a4e142c0ec87850e8a177407e8359081116a610b888309f2115443a81610f0a14da1fcc1270ad60e3c125800501ce1344093856b071e092c00280e70a420034a4c812281cf13e407385a8871f049c1fc838f0996082e30a91c308aa082a1c7c127071e18561b081bd0a4e183e3cf850a8a870794aa643f98ad6049c13e82170a86132c8e1851f0a461e7c285835d08b2407400283f91341150e0938521071f0034a4c838e88f3104c88789191906007c8ee438f824e15ac23c827d842e220c27c84550a86082c29387848417085c4978537119a058410541c58f760da2093c127038a185413e436986c206f486c852f058a0e3a13ec777024e0714006856b13ea3c245528b350d624ba457386592a1a30520e2c56b024e092c002800d038a132c34c8809061a183c1b4827d0d561cbc59f84d716791cbe11f872f02560c421b4c1bd06d214ba39cc23f0621183e2b581270496) (q (ReplayFast.packedGroup 6 0x519c5df84cb02b9058e2b090b1185d05765bf8b6b1792284c55a846f29d9012e025819d0ef5056e33a8d1081c30e8c1d5844280ff11fc60e4071817a2e8a022c8272ec1001e022807f094a01c4003815a80ff01fc0038071008a15ac36e85f301c21acc3a187590ede2ae45a38b7100c22f420adc56b0db9048e59581371b41047e55c8ba3199e129c5d84117826e2e8a06ccc17026e2b12022c07f00e2001c06c816f063259fc1a188d511b22d1c5b88ab90eba1ac4ad583112a06011409685530aaa1b2a070c5b50d22219206cc00700e2036403f8a19168e2ae411f812f01c22f5c963815b0c022f445b8855105323b5c10440e18d561acc3ac820916e1036603880070ad61b742ee800700e201fc2b5824b168e08fc7078a19157204bc39c407180e2036400382971182230c45d839929521ea43ef93d9116503663048071000e211c45b9137099615ac06c88c1026622ec1cc83c9277222ca06ccf61226d01c61cf8071000e1a2c35286a30b6a13dc265944501260364070856b0496050c23889551552281c05e8b7881c3594405081170ef903665058b3b08761ce40978aac818718840984093a88a149c04940a5a702198c9c840a1847e2d12038c0070ad644dc038824b0d16132c9db85b5014a028406192c706c206f40e28369007e18041ba852b0b364a6c31085930b2a03f408188ed0fde1b1c19981c11e76065c36f83f706f22c6c1658b288187001c03880a5014244dc345888909964edc89485b501c2030c06c856101b2540c8748663023e2554780930e823f0e445818cd71afe34743fe89b708f2362a070c0e1067610ec1cc828a81c316d408f95030d66038418886630cca1dbc1a7840f0696048c57c950d1a4d048e4aa8b0b1b4a072ca5f411f8b6a540c32b80e1069e456a070c37507d6209c29a40a1a26e15ac125868b111205bc26593b70b6a0c6455280a1258e0d841b483750a564a6c2ca80e501fa040c3f783330382065c0c140a18efa5944355895501410296052807081b3541487495b51b29029689b93b7000e066c0fd868b099616d41b783330b2a166496381311a024e5c5b48ab3167e11445e040a1847e2cea038d12900e2001c41383eb0a6a024e9db92c706c216541e54071998201c4baf868b276e0dd41b0852d01b2163c102407180e20dbc0494071a76e16549638070812707a41e5404f94120e745054037847e2802003c07f0ad6001c01b801b0052519c43d8949115a04fc09780930036025c01580950236240c12886df1ef23d3c2d7834506e23df201bc007006e552c03f804f0142101a027c0372a9601fc00387d50be6208c3eb87ab22360384aa5804f02c602941cc951e81c3028401b40a584720a5203ac1b5234d00dea3380070faa01fc135961b101a1fac070803700ea04bc5988ae316560574562403780fe001ca3387d504d6586c3eb911b006e013c05282fb0ad60fd40b140a5ac361f5c88d804f023e048a01bd46700fe001c01b87d504d6586c3eb911b014a0a1c16c82fb847e082437742d9ac361ce2143c2ff184d09aea33807f0ad6001c3ea826b0256101c2f987d70d2209a42b087dd078e393433a84c120f61dd42da831505f509aea33807f0ad6001c3ea82870be61f5c88d804f05b209ac0b184e917d90b6603f87d72236013c0b1839905b10a1ea33807f000e1f542f987d7223609a42b086911c9a0c141e387d5062e08e411f82ff184e15941cd83ad06da1d3414342ff8be62b145fb87fd183d0bee34882690ac2393433a8357078e15dc1c884c101720bcc2e1828705f65b4c5c485b3069a0d7c3d040e1953a2a8c5288a9f02ba28b2027ccdb0f92305a01bc037009e001c03f8cc10a0e23c42038143284209ac20880e11f2109ae3eb950f2236047e1cc8162806f047c1358037258e0d84295881d19b900de003839b1c4200da135c00706e60dbc32041f18d02132208fce2b0a59013ea33804e81d306f41b092c721b20e4c29740d9876a0812061c6ab0d6233ca050c56b00f70bf434885d1052a0cd4074804b24a5013e027800701861a441e382690a0a035c03d81b7006a028425e40c38d2209ac29684ab07024b0c0f8404f800e10ac08f835f01be1a4413482ff0d8e5a6406c86410752030c027859b0881047e246836d0d2209a42b083571c9a19d41868561159e047c2fc80c3009201545fa448d8d2215840118750885710ac1af87988857001c215848c896f06f4297448d8d221584011875106c214b2215c0070ad6141439643cbad3a57ca0f8c2692aa607c43a843b58ce25ce4b6795f687371a443d040a580fe001c2b5849907ba147c1bb83cd0faa1a4413483cb1caa1bb414a834f06ba0d7c05285b508b21e7c2d982870a9e48d4220843d07220fdc2b887d921420e6c89886811b7e22bc6e0439b986e37c459884511a0d0e4e7e58532861f13dc89b42d186ea5d7c1ae845904c359bc39b425b84a21124017813f2649082e35886ad149d045e3558b0e81430c3c08b869880f700742d586752501001e00382970132024c014801b0056025403f856b00f6511410b8949115a046c12886df061204ac0a3887d04b60c5c4da86630e9e06d49f0407b800e00ac03f856b28ce01ec4d289dd138a0354063802d003615ac4b2848d08de29d44da93af131e0ed427f839904c1001e00380a102de) (ReplayFast.packedGroup 6 0x7a403883eb010a16248a59197079a110405b80270b6502161d183ab06da1b22038c0450ab2142c1ae84592386098428f8377079a038c0388441086e02b428a873480e3132c2ac86910756038433787352b1609b424886012aa6052c5d8967317ad0066049811f012601b40f480710ab21a4400c83eb104e14dc24c884f05561c9412f85888033017403681e900e2024c5eb8bb10d0200642328149051a14442ac8691054a0a541ba914b25b20214155835d217a071c0b3829f02aa253c36787cf0b66474444d80bd2d1e2a7200cc05d029201b40f4807101260a3428885590d220abc1ba8023052a452c96c808505560a7c08688350a6e079422f85b323a20062157c05d012601b40f482a48033286400c8b92854b05242ac8691052a4b640b3829f054a1304392813e854b0dbc037429f8afe18cc112837e852b15641f682bb0b110a36348829b074e09ec155828d104e0fac8cb83cd088253bc05b8130851b1a440a482d12366110414694ef08b2189409842058292142c1ae8204852754f444a8588840f49d4285419b808a085c44184f908aa14dc073819b163a21d4197850a80e328645d88bd70d5601c455c420581c611f414941e984ce024a05ec9fb039a2982049c06d000e2f2c02e8007061e2e74003944501260e345d58a13017a2ad20abc47d05ed01b60ab811f00da055a0e2c8910d71057636a86f52a7a0a3a059c0b31459055e143805d02ae511430a85f3000e353c6dc827d1b3a133c249950d1649055e143800702ae050c58294670a0636e454c83251b3a056e701954e82af01743ea8007061e353c6188de71b72072c54c86ab09ba201c41187950dae1ed45928157025e14446b9846b0862028c000842d07ee056c1e983b710fa37320adc6ab000e22f45348e570c023794172869104d215840a4864123de0bb456785fe82af09ec003830f164a072c3558db9186233e418487fd1b9a055c6f28f6b069e0e6a0abc1a50752081a0a2cbaf078a2ada059ca6d0286101c05986db13f901ee359875900f30824528405d80ba01e45be807b00ba01e45bc800d06762b9a03dc05d02ba2e1403cc07b00f20174003811f1a8101ee143807a81ff04dc574407b80f201740038d4080f301e408f828700f3001c02e8079067600345738d2c80f308140ae807900ba34cc6ad868105d6572203cc15d00ba001c6a7405d83d2017403c8bc3000e047c5df407980f2047c036807980ba07a400382871bad017607f805d0cd207a403c807b00ba0034715858515ce2eba07fc07900ba01ec0f4800700ca07145e44079840a017602e811f000e01e403d800d071a2d9a03cc05d023e0174036c2690ba21a4417e8295028a0cd4b3d83c700f2094202ec07b09da00340f4815d000e370c34e88131022206c85087d302ae1b8c0228bc90ab2017427f852d01fe056c054806d12265a9a036c48716da15fc03690c9097e5a4c28d40ff92c603fa0adc5591c4a21641a640ff89da370c974405d800e07a403d8157179200342768dc30d3a206c3e9805d083a2e440068dc30d3a206c3e988112142204c3df829b074e03fc247853d227607ec232834f0882465c1ba415780f607a4348826902ae17344bb415784d21a4400684ed1b861a7440d87d3102242840038de91b6e1aec1be829f083a0d041a78d9b092e35c454b96990b6e372a03dc07b02ba07a46ef80071bb2047e34895810b92055c34895810b9254641bf80591e3101ee03d820502ba07a45e98007058901ee0ae807b02b62f5c355811e82b705740f48bd3000e2f2c5eb8bb101d209d45c940e989aa11a41c7407b81d20a9403d415784d20dfa03dc15d00f607a418685d72b0613fca5c82fd2a325d5c3298239048e477424f815706660abcbb0815a855f101c0a182ae8667305c60f8ac50c862fda0abd0b30be2055cb57430d9be637041868da2854b03a403d81e902ba0a9426a83431b810a960ae80e900f60a940f48333068712642eb96f12dd2110cb0643339be60b4c1c7407b82ba001c6f5807b02ba001c6ce8db9061b1aac1be882280f707a40ae800700f6379a074c1e902ba001c29680e917a60b163348bca81d314b40ae81e901d20b1217fc391228d0b1600382c51bcd0bee17e95190bae5d5c2ad9555048a5bd431442d995aa02a20adc15b2c190aae24c82aa80bb1264348855905564c4c02e41e983d2057416c8bc51752003433e84db1a5e4ba216cc1e905b218c417d8287840a0a1a17dc00d000e36bc33e84db06b64ba216cc1e902ba18c41028007050e3762074c361037a12dc07490d903ee5b9cbaf42abaaf656e20f4c1e909da439432a82ca83d307a4237815d176213545b886b124110a961d3960706ee0a92153c6910b9a23120f4c2050c6207a4143c6910b9a1564ae482692d86118414382f50c5e0dfc950428784d2156434885cd06ae5b0c4b482aa84d7035c28c849d1c5107a60f482058d1e0d841d087a083d30574003846f03d213541c6920883d336ecad98db883972a6c1a08dea8337126499a85ab074a110c153415d8d16001c18c93b7226e132c13394672252092c0ae816f008a066c9638361007e38ac3158595046a039410987ef06660dd40e08197033a03f40c18b1905962c8a0cdc15d000e44dc265826728ce1a2c444838d156a2eac2538b9c82bb44dc8948267000e))))) (q (q (q (ReplayFast.packedGroup 6 0x189c09b8af1050a132c0fa4177842e042c27c901d2961059e0a2800718be1a0c8ad4165828a001c254415f828a001c254815f000e059419f8c5115920cec3eb87a7114604520b2c15f028a25940738157022a059426594b9042e153422a848102ce13c429387870c1d059e0a2815f022a332c692849315ee04dc57b833b0fae0a743d38d3f095e0e440094165828a057c692849315ee04dc19d930e82bf051453580e682af001c16680070fa2317a0a2c145022905260038428828b0514a3390cb0996281c27d8b7709260ceca868aa8828f281c27d8b76828b001c19e9467169904d609a8d57000e1baa09ac145026a05246a2814702aa114c691415589f6432a0a4d0cb09fa05160a28a60828f04d46ac800718ba0d446644145800e0cf462e4135970656b401f412d80820d44a42412791625d6c41b411596f2001c629833f28ce34ca04cc099082e0e1c99240e7970a001c21240e5ad0a2d7a038c0710f8631fc2728ca281c32b4c0518be281a707bc5f440c1961a358a05ec007007901de26b94fc802b104c00a8721196900563188ad9196a005437d8cb8802b0054651841300ee02f49498291262a06cc9758c4a817b126463f8c8d099a51a41c5883907221f4c97f910e802b104c3908cb5018208e42908cb90ac2005414892cb0c0211144948523017a32fc419809b0e7a0adc5f440c197d20304493892316be5aa4655823f010a540c18885530aaa04bc09a812d0709033e2e4869481831aac3578cb90a42326205fc29124dd02f6b3886b6812705ec1e640858b72317a03bc6010c0614c465840718f862912036c9f92ddd0196310883680bb3c7ca8b404b99d25a7a022ce17008a0f6c0dc402dad9227fa014ce9714590036017801d04a1001e006804b00ba001c76d806500520d84597850a80530034014801b009601740038edb00ca01b40a38f3701aa034c317804b042e1564348800d01aa034c063802d0036020c1e681a70b660c0c21a406d9db603540638ecd0916220a032c00704ce003479b897f00ba0a5c068809900520194603807106c212dc03688c30cfa1a7440887af057a3cea036cc0700d901c60038267001a01946038f3712fe017414b806d29322372036c9a5115a129c4c74065801a001c79b897f00ba0a5c9d78065118619f406092e880cb25244d288ad0ffa26d2003c05d001a001c465405d854e0034a338297000e25044e8895d02ca204c4cd867d29fd012e006804b04ce0174006804b04d21a442e68f851fa10176423834111b5012e006800710e60d044e894671195011e7948a9e808b1bc480086f1270a3d7a013ce1325d1008e27c88d7036e057a00cc4f904d50036013811f0046012c022802700ba085c00c800d0d26019429092c706c21e14300850b11060b942688e2b008e26f405488030472452c96c84a32c1a0c140a28ba080cb0174011802700960064006819b09a252645d9867d00ca4ba2023c0850b12011c10e9197134215142204027809601740118019004e049c1258005000e074c34b800d179a0e34a4b4027800e012c00c8bc900460174125800d000a01b434b80270a424b1c1b08c0f0c022e9c2854027871a009a036c0e70b51012e02e8023009601b417e9555090a0812036c28700950196358843b081e018a025c00700320174011827d0d2e18541c6800d004f5264b3492e88047017401385270032001c3ea92c706c2008c03240278032009c0258007023e0192025c0270032012c37c96bf0cf61aac00692e90d561acc38b86930f0213cc0518189103e281a025c05d000e006401380652d7e0034146858b2931009e02e8019004e0bf40a48071017e012c2eb95550dc212140ab404b817e54f411c800d0d26001c0e5838d0cf601b433d800d00964ba2038c05d004e0bf429d406d80da20140a18b0500020f44275867280db55ec12d404b800e1fa43c484df046227da013c2870032001c34981cb0f06001c006880a803307a402e809300da006434785270a424b1c1b081bd03e6008c10b850b0f0a1d9c3a282d7220203f444180e50ab238ac60e80270b0216242c9821d157207345c240278ab205bc18c9105081a49dc47481a706523f442bf81831571008e3478e550b3a1654011858304520cda00cc05d00da024c0f48019023e066c013804b00e22c741f582e5008a085c2f9816f0a720c648e184cb0a6e02f403b812b043a112c0cb80bb079a2654278849105be05dc5b1830301ca3b1408a8823261e1c545848d0503a902f64129101033a256a03bc11f008a14dc2f981a72586100411c914b079a02f42f988070dae1564348858100ee16d4ad885b2817b30d459682431af101de2f9832900ee5832038c11f042e0a4c0229105081a584405689a1099607041f580710a6d02b6081893280e30e442f9816f0ab20c640d3814b00e212442e38f3b2c1a02b493a96d70e920ca40c180e5060502b632c866316260bc458440718be6208c9c087b51b0e07c46d3404b8126047c0f4802700da017400c8293033601142ac869100e216242c0914b043a02b491b91cf0096470a056c2170be626840d384cb040e01de2488ab92a1a2e8a038c391220a1034b08807712660414067807080ef085c2f989a1034e132c103849127022e8a038c6070a6e01dc12f8728804f017403680930032047c02285590d22) (q (ReplayFast.packedGroup 6 0x27c0a080ef1f7e05d47b940ef82f206147a4409f9fe205e481b4073810a121c01380e500e604ac0778141013e02c2077c0bf010a121c01392a104de541c718842281cb001c1a08c6e8163001c81b8fa722d2067c7f8817d030101c623489ba8073021411480850072009c05f84ef04d207fc30c93eb028604bc2838fab1eea43bc91d94c51c6a0fcc7d34039804e0214003823104d202e4bab82fd2c16194c24191dd010259ec2d286192b02050c038812f0a0210cc7cf8e351f563e4c7d2803901dd009e0038a39000e009c52086ad224e2914088808515ce28f2013c007010a28f48938a4509ae19f401e8a3f0162156cb7a8a35146614142348027071e16f452382bf148502c6042800701ca28fc08382610a0e291451b8a3d1466138408480b1148a384c13982ce821328dc51e8a3309c2290c2de8e130595041e042962281cb0214b118007007a2912042c007010a0424072912714890396084808501ca449c4fe40e5a24e0214084810715320394536826126362a7c1838a2d005204940ad835914a22a74768845082b728b455186ab15320c1c3eb911b0fba0c5c0958a6317da4f641c893251522101452841258212021420383170eb20494aa88aa2824b0d6410586b2820f001c042810901ca29b4130931b060e041ca1a8a510d6228b41e0815b153a049418f826d0dee5bd41d3852111dd09b60428109151229f4192831282b7156c29092a12dea2a441c88a7d064a5592092c109010a3dac528410794a21ac454f8a2d0d060d442028a9103d22a74b6891c726750396084808501ca449c51640e588420424042815b02ba449c1368a9f01ca2a6417e80a30842298c1cb81250ca6121490e91eb020d0496147844900423c9c70d83e1168642f479040e585fa028c084842102ba0394042887b0ca65d5cb7495832de2121416e81b7006a2944b3d9023187256041988125153a0e0460085a284db056c0849127010a09b411c802925da298c235859710762a72136c631014604240428a6308d609b454c8bed0e0509b605180850212298c2358559010a04242c08a5107221ac446f415b84da1aac0848085261a056a136c109010a062650c8f951435056e50c8877141a281c8848a0a82131a4c0038085067e214c0848005146a54f44f1815b286a28e40ab867d09b609b4195844682b70cfc042800714720214003833f021228d43498261000a19ec4f1953d02ae136ca4c826d022230e42234109810a001c19f89e9007a06243498261263628c43588109286a056c23a8a3a82b7290c34981e914820444af484cb11260c92084c007010a0cfc0848521147504260428007067e287451889e9036a4bac14c83591481039620386668173001ca4780e4810b0cf41a0912704d2001c646812f16be056c0428cab0c32169c63780a3017214440008cb90d561864637810925da24ac95083f715c10426625830918de32c468a863d193102e60038c6f015614846258cb10ee63262042c007125202e4625832b0b4e32d41ac8cb1010a114205cc0070b4e09f465a82fd08ee0fec63785110146000405c810918de32c464690bb193109f60038cb904e31aac39c85b902ad056e0a180070682449c1348c8d18fe16c4097850302b509b62de8dfd25d109a619e800706822b62130c007291e0c8c52240ab8c42333434680aa84bf0e44662425b800e53d2127c5cd1e6102be02883a709f204f406b8011a9de02bca7c801080ef19f41d38cc511ca01dc23283f7222108c62ea82298d461aa433596f50a0102ae67b8e212162295c055403387d608a2010c033004209420e6c00718ee073419f8d9884530c0c2ec968c840f55f45d142058ff214b2101c509083d07d60798202827f118c071411d828604fc08e84ba83e3093c17141ef8de609c20f4ccc725d9074e003803d2b210736a338b9a83970f044b083ba838f139c08a41c18d060a820dec2b125f104b6341812c83730a4457f8512833b001c19e8b6083372b6409b8c7e832f04dc4104189800e564a0c1d1f728d105ee19f8bb0814f007c053416b800e0f0a0b3c31b0b890596003808882bf59fc5e540ff83ca07e42428534817f04d4003814502ae039c0af80bf135e0cfc0548bd9189e091412382391592242c19d80a300be090c40387950dae0594232846d0c72315c01191c318a2132c07f4165852210b41fb926f0222316c2f1863a817f0514604816702be051468b800718be04d419d80bf063a05ec2438d4705a6208c38a816506ea07ec0b5964315ee132c051890710ba3b2c1c88d2522d2130a0b2c33b026a057c0a280bf02f6201c36b82d302ce0b9431f932d0c0216d40b296291ab505963008165028a001c09a86031aaa4c2c976914f2db505ee0b3814512ca001c62f80e702ae142c66583511ab605de29285270f3d02fe0b38165026a057c0a28d17000e317c183896501ce055c19d8ccb15ee028c403880d1ed61e543b28d5524ce0efc05f8291036a0fdc4848d3f1fc211746a383f10a15059e0b2813502be051468b800718be0c1c19d834f02ce351c6048af71046203405187970eca3f841fb8ccb017f3dac93380bf1aa9059e0a2815701ce302410b834f02ca057c0038c5f060e259419d81671ab60d8c1b28115199605dc69284930fae20347b596490eca35542a79267052249bc4848af71226) (ReplayFast.packedGroup 6 0x1ad418a818901f22b0c50240378172043c09a8a13006e013c50584b10f521f7c3d386932a1e053c355819c806f02e4344912928d6039c0878a09014211ac01b8a11090e38049044037821e282409a8a1301ce0e5c05c86892252449c86580a10b6a11ac8738a150ac25a6c01b8a0b2a1e19742c84037828213dc25a848703e200dc82840f9826a284c2da80f90aed043e5008a05031628641368a1b108e04c45088143021e02820a1c6b1219e132c16580e6826304d4509868713ca050c050826b08a22854310817524d604c20a1c9e50a42283c0da868703e6211c205877f142a094c49d8143276909b6355818b143204d401b86b30eb2001c5018307062e24ec07391292196028426584f707c62842135c5b901cd06762da8188831704d405e8a12826b52f405c40f9872e039a050c19d17862adc0c5800716ba0c1c5d780f9174213341e280a104e503e60c58149175e2d140ce8bc304d604acba384fb111257445ea866d0b6a03e45e48e29026a03a45c8426b84b62f4c0038b5d04da0cf41358a1684db062c1368ab717422ebc5b78b4504fa09c45e7427d833a2f0c09b933f0f5a1d643d187650f521d040308273a97a2f22138c6210d0e4b1c093426d975e2e840ce8bc3156e04dc99f87ab17aa1aac41141498292285a135c4fb266108c6003965283eb077c0fa41ef8b2a07ba00ccecd003108a6003965a8443175c98c4039807201ca105cecd04d507fe76687fe83b707dcb5b40038c46000a0e4c29712f506fe35681be835b1aacb1e419f800e53a20cec149142e085c0c584fd288a153436990c510ea0074a40418b84b62f4a0c3c12f2b45052619e800716b9045600395fe81cf045455480e716ee04dc0c384cb06760092073c18701ce13ec0a44187a196039a0c2c031017d051e34a86dc81df02fc00380ef169a5d5c30b80ef000e02fc5a681472eae175c98c803108ca180462f8c5718c2572c08a4147817e175c0138031000e315ca9b82e71f2a1ee433584cb18c2314408a958f1056550a077c0bf00620cfc19e80ef170a2df42ea8f950d521a8c0a38115170e132c335954310561602077c307017e175c0c281872a6e0b9c7ca866b0996563c2c18115072208e488387a321425d5c300946901dd061e05f833f060e3024665896508ce30e46ad8f031aa9061605f85d7067a0cfc0188007297a25945318d252eae4c6417e87ff08ae5a8c244861722a10606106861c82731b5c3ca87df05d20e5c09c417d8b6a01ca0bcc0072bf905d6310942682c706b49e496d0823f047c6788007067e310a08fc11f224d0496489892a823f174c5b4411d94522c4a084c407007a2c1207fc0070b4d027e04f8be881bf1a3415540dd81a212dc04440c78aa24912035c8930a320e9c2bd84c31b56047202ac055098501662438dfa80ab015408e40318b9201ac290806b024a0374063805900623cea02cc06b024a037428f85232dfe042402c87612aaa193407f837480b3042400380590a8a121406f86d30109037e942864e80b3049408495192b02016406f83b0818f534c06340dd89320e0a063c125018e586206acce3153902ceb66858280d701ac2eb80b30c9a5554242816503ca04241ba40b385fa01ae2e4806b06f63b6c08480d50c9607dc2a28875010901ae1bd966f2a324a14035837b14ba59bc06e811f03ee54640928109225208740d3889b0165047e2e4810901bf042c04240dd86f6118c0848647125d01ae76d806b0b920dec06a80dd01be07e40b181250152452c084811f2e7a57ec323837482c7049405480c7022204242a685592b02132c93b805921460924316965a81ab59bc8fe81c880d701ac06a80d10a6e180482f406b8c0201ac2ea85e52a7101ae0b1860102ea0be40928109018e05e40ed85450c9207dc43a88a500d629b45168a51151227f454e8773152105e630085c90c9505d617c81250152432408481750c96076c2a281f7035e02120bac1250152192496c90c90212001ca47810b043a5ac20b1c601158d056e3618374824b546423f8ff7018e049421e8abd0812116c2bf852303b20fea092c47f232e17243294109824a175c10b81090171049610b808482131754084854b0d5104262ea80c72a72042435082208213175427e8084820f15742c34101800e0daa077c3c515f103965368ebd13f9031eb6a96ca81632ccc11f8b58806f00dc509409f847e32aa032c68d02c60192039c027010a449c19e80072b6e2a4a013c085000e009c0398341224e328a039d127007101c60038b4c807300e40408039000e32ac038802700e6027c65a4015802a326204fc00704d204bc13885a680e7001c01380b9007232ac03886ab1872169c65894730d661d043ac876f000e09a40308c4a80e300e40038071224e01cc040892908ce00e400391270102009c65a815709de001c1fc8c4a8103001c01e959280e7001c6898cb880e3009c05c8f950339015e638846d196d00e68938039010a001c05c80572eae0bf432996a308ae031c244866922a1015e013803901ca02140038487017e13bc038807301de027c0808fa70162015c924818b0196020474c4101830e061474c85bf206d03be04292a101de040491a850507d1040604f90851e5e109c848409f810a1412039c085090e009c039809f27f903bea8385050641027e02680810202))) (q (ReplayFast.packedGroup 6 0x1ab411f807a80df27f429c8047153a04ac20380511532053c0378a2c811b0e5c531406f82fa1142023c14f00de08e40238407025e0822023c06f047227f40a786b1008e2a640468a9f10f6049c5368133223601e409580b9048e091451680e5036e04e454993c500be1e5c1488aff1fc104e6042857f098104ce0a786b10fad049e093812f8eb2053c35886b2824f09ec0238a99074e01bc11c887b00f204ac05c849d098101be0238a9901760e440a786b1011a2a7c03783a7021e29b407295e080df011c54c814f0d6229f4203806f1511023e23680bb25da0e442da87fb1a164e62023c135000e29144fe808f1546023454f86b1024e29b451680e5025e06d454885211526011c04e88df09961c6410f412f8d1a1884362834f077e1dac3a0820f0522396a093c08f15461a3431086c5069e27f472d86fb25960a4454883f724ce06d4978408f811e024604883d68117399c045408f811e29b4046856b0c0214c496583f7068e1f740148a910ad605842b980ff8cc605fa048c6830115023e0468a9f0d56201c2b5810f02c204e2046cc390171022e0038a4480e3001c038808d011e0cfc975890480e301c404890cb09ee13f4045802710c1022e86584cb09fa022c013883e8117022c38887a7026e12b4249802710cd022e046808b25f10246455812f13aa02444c686ad011a022ca4140919156240409789d501fe273c04680910116023c4a38e730ed61d043ca87ed024e0adc57285ec81ff04bc4ea80ff120104be4558901011a022c047894728f21dac3b687410f2a1c54a3792f9139e26340938add017503fe045808f20c24c5ca37407181fe01c409789b3012204cc84c89a2826701c407f812f0f8e1dbca3c8946825f02340978133004e219c8e587c70ede51e442a4133825e009c435412fa196023404584fb025e25f449c94790eda1c5497c8898825f432c27d812f0f8e1dbca3c812f0f821e9c498892d092a55a4a5e893e825f023404892e1213225e207fc071011a02444d48997092e144c3e3811f0ede51e2038c07101fe432c265812f023e252c3558133126213ec42a95a9111504ce046808b2906222a097c08d011e4baa07fc8ab00e22784355808d01162404359882329061c5c3a18797131a075409389c080e30234045807101fe251ca3c876b0eda1d043ca871511564be40ea898d02564c94480812787220244045808f28de273ca9883a712e503fe097814301fe049c0978133028603fc046808b011e51e43b5876d0e821c54a37818710e2099c42840ff82661a1c046808b111203fca3c876d0e2a4be4003890c81ff1a1c444808d011603fa0a1c1330d0e0234045833d028622240a4947901ff24c409b92f9225a03fa0a4c08d0116023c3b5876d0e821c54a3792f9130613d445f41438116023c42a94790ed61d04a37884509ea21c2099c6871116022c04794790ed61d04a3788a109ea2202097c885011a04bcba3884b11c24bcc0c3412f811a022c09981d5025e1c42099c13711d504be3d3808d01160754387876528f203fa093c02710a903fe4968931010e24d2038c9c311e6227486584cb0d0e03fc038808d0116073409b92f9298e1c42038d74700e103fe11f89b909ea2322038c02710dd019626590cb064900b6889802c804f0cf400380271696001c013806502de01c4894814901fe2d5c5a986b10285009e032816f0ba6009a07fc06502de009c2e9816f00e201940038027219613dc07f81330d3e2d4c89494bd09264ea40a48b592af21e9c5ad8127068e18845b040ff8ba62d42032c34102de09a409780b9004e001c2e68cab0b6a03fc04f81571972019465884511895055e355831080e305bc0ab816f004e01c42ed80be82cf09341dc83e707a905865f6810e827f07b409f414dace20e246e240ff810203fa08cc1c30b56046425e4105893247f2043c4cf2a7501be01284cf01dd015620d8f3a806700cc26d81f303e2015410b84cb00de021c0fb81f905de06bc13f814d01f226ba043c1f303e201544418455042e132c0ac808706ea1e1c1b081050da5021e02a81f103e601bc4418455000e0a22037c1f303e20154265806f02c25d84043821882c3220c10b8159258e0d843c2850b0c8e2cba037c05503e607c4441821709961b4c8a484c3027a4312019c1f303e201544418455042e132c037808902c20564a5881050f0e038c1ba82f905ea00cc8a4968082c301bc01e81f103e6132c02a811103f207dc44182170da60bbc373808704fe09e407c8167190d01be02a81f303e2220c10b84cb038e05640b0821906be01bc0a691490975056644191fd02b254040d841c783e207cc4f780551106085c08892c706c2149c3c286010a160b9432381c682170854240810a83e7061405e8696838f200c4cf4185830a071c0f9818589b606140f841f3867e001c63941f1800e3432008c0d700a20e9c09e933500210156af282230996020407c80850afe01520ebd2e9000e0b820cec4c501c61b1416a86508317001c65541898d56050a0bac4d5071d053e01b94670269050e26a82ca8283519c01b413594a2001c0eb4131810a176c01b410f828a055a07cc5190151039e1a89604809f15e4b4d4037806e132c86580b8806f09843448261009e286c0878a090d561f5c3ee8037062a03e4351404f84c21a4c01b810f1412) (q (ReplayFast.packedGroup 6 0x4ba2005c00b03a6059400d812b00161484349802b000e00742f48108803b001c294852b0f3e01f41098375014e069a00dc053000a063c0058053000a14a400d801d001a2444010953d0a561e7c5298ef5005601f4109810d06ea069c3c28770805714ac022401b80a60014005802b00360942029c5210d26014c04a8097052e4ebcb7f891f03ba018c24881c880a702f400e80530066002c00381331286023434e40538a5214ac3cf841300a6084c2ec8cdd0c6d014e1ba83630d86014a053c6c103b605b4193800d14ce19da046c00b046a46fa00ec0810017002c290869309fe029c046800b0b6a001c019801d00c71ac4356819507be018a053c127011a1a4c00385cd17ca032a046c521001632ec005808d014e0442046c00b011a029e2ad92ed1242104c976855b12262482046c00b000e384c00ec01d0073195c33c867d0cfe08c461f808d17bd00de01380388017148434980370016141407c400baaf600dc9d784990a4202fc99493351c520e942be800b014e391468a82490a56105435e86c10f3e24241ba821b220502fe09a8037a75e126416c80bf0afe4c9499a81a10276391401b83610d8208aa01bc57f264a037424c85210a520dd42cd917505024d9c8378e5b006d02fe29080dd03fe121c24c813f036204e499281a31c8a541c13780be827f0b649508565027e0b649d7824502720e1c994413faaf61264adc91d512121afc007413985b214ac05584b9074e22542bf84cb02220e044c092f5195e22d209ac6930a421412099c6fb022104be30a87d4818b077c16081f50e3e031206ec0310cd24ebc06e412986da3f6a093cf370cd104864cc80a8823313b40e6407180e25cb2062c0710189005e0388016821f01c48ac41039aee304414c8cd281df226c0d3800881cb1d943de81b503724b9a06fc00701de12a206ac13709b20c5a065cb8b0e1102de43e9324809f085c0038883009e1702058c38f2b561fc4a8183cf19a9013e0fc804e80ef001c0e988e500ee11a418040658d6a44a403240ad80de1a1c84f8065004e52f45464065815a02dc2b58065016202e60138140816302440378687126e16e484f80b10552308a05bc0ad0122363c612839921960d549ec84cb0fc21eac48b8b14816301bc3438091126e427c6d440ad804e02b4a338a0e815b5d1c037409180de03bc01f408d861229da045c007192d01ee003833f16a901e6539833d18e901be5de806f28ce3752037c0072b7900e601c833f001101566dc87fd1b9900de8a592d900a90076088818525d1003e01b806f16e200746148079178a01ec0fd8bbb157206d414e8129001e4e5c248820680f700747ed807906ea209c1f5852e80f300dc7ed806f01720074003821706ea01240448b71104e2eec5af8ab9168e125c34281b5133a472c21c854f0f8e0c743b793db19524b9c2658bd10522470c05b85f880df00dc00e806b8092001c19f8b55154e0d9c5a54037804e001c7ca912b00d6191430f808906ea04fc109803680d700ecb1c801d2e3214bc027c82705dd01260bd800716a500760038089007600741068213008b333429480e28077009c01b401d804e00dc0228521000e0074027803b1f2a0122027c0072256012627f86d2807700740038375008a14842ca8257253619142c980cb01fa02fca58804909fe1a7c01d81a722ae05b201dc00728764a3410e844b0076259c02789508077001c01d844102ce10040584049800e19c425096b7034e184c305896702ce00ec058401d86ea01142908103003a13fcb458f94803b0dd408180830092007400381ab0a5605b2022c00709320dd402284bb015a1b4a022cccd2e8e14a49d7852b03b202fc29083ef000e038c88080fd00d64c940d39277268605b4022802f003a04844e481d3157101ae24c84b91c8a438c13780df248101966c68b99000e00f4a338d90808f009c00440299bd614846ec400980120194037849900520fdc28e8505023100a60048a9300d629b40238a9d0d5a00a454f806500de1fec1c88505266901be0048a9300522a7c0358a6d008e2a7435680d5100e1e540728fe0805301ec54c80650012011c54e802900de1414994933502560e44b26807880df011c03580d5008e2a7403d8a990aa201ac536802900de01ac072407b93fa28b40358a6d00122a4c0238a9d0d5a043c13b958080d70194035807b04ea2a6203dc047153a053c35689fd100e1acc3a087590ede0184516406b80d6011c54e86ad153e295403d8a9901164e6487382ff1b79022e0b0807b808e2a7403286ad00a21acc095875900f208e414d406b80ca00240358a9900f628b40238a9d02c2557a03dc065145a00240238a9d10f6053c4fe806b153200a43f2406b8a0a01aa032c047153a101c35686b30eb201e411c80292d522862004c00901ca011c03280d514da2a74356807b00622a7c087846b23da10b203dc0470012019407280d514da2a7454c80290aa201be046842e80cb019454f80310052019454f8031153227f40048a6d008e2a742af83dd14f901962908aa3008e2a743018090801304d40378a2d0012148403d400980de28b4032827b13fa011c54e8a91036a39cc3b6871503aa002404d94ee80cb27f40238a9d14fa01ec2908a91036a39cc3b487a700ca4ec203dc047154601ec54c803114aa022a03dc047153a) (ReplayFast.packedGroup 6 0x4a0a01ed0cf09fa14e403990cf09fa174c01d40378936158c72840358a420012019cde5164a33e44268c3080432b643428b1280270204023400b807a025c00980210062002c265806b041600ca005c693002600f401085d7006e002c0ff803381ba008e01885d71171002e01a833f2932002c0334021804200cc01a80230016075a019c0210065008e00582c8804300f40098f370ab6008402780a9004617342ad81248047091404680230b9a0212027c013007a29ac01a800b009e015c19f8067990205cc56d4057812e139ca9f404f806a025c68f949880430cfc0108035002600f404b804f099613b4035820b18ce121c070846b0e3a093a027c04f007a002c2ad803500265264640825907222052027c03d002629ac01e8035090e52640058beb194a31c402b871d15b6028c6fd81d6804300f42ad80350026025c19f8d1b102a002cb41869d10261e9419f8391004231f448b8ad680430cfc650800b196e0e9c0104035802600f434980970b6a0a5c2de869b0222342466280370472091c122839104220cfc02780351941013e19f802312b231f422786cc806b002c65b803514d631f402781e90009013e958941b07ee1e8c98590a1033100d60058cb700432f9c636807915ad004e0448021001608a433d803b012e004c088869d1032204436b90a129e600d4050961326764d7c237834f05ca142c0bc403580421a4c00582290cf6044434e8811214200f42ac95190b9256048a592d9016600d411280490a2e0b1a009c021007a025c00985bd00cd0086349809709b60122009c693001608a433d803b007a025c34e88130f7e004c08a804900420e9c0d2800500ee05e406784f9009d00863498049007a0084033c0cf04b50086180803d00760b6400582290cf6025c033860112124c2c037822707ee5b6c2bf809921320012009c693001608a433d869d10261e9401e809700924424180802100260e44a0b409183ee13e49ef403d807a025c04884db067e321a048c33f007a074c0058693195a1aac33d92e90b7a044461c816a80f716d40a3406f83de2eb2032c397012d010e19e8008805b16e404b401988d6025a002c007012e01ec048806f00ca001426980191b9a16e40168c27047e010cad583112abe0e440958dcf150e130c00180ad1b5a132c0588dc6815b158464c806f19d60d4434189b5004e2eec004888309f2119440482db045a098c0b4850b0c021164afd86e701e1024600280650032373403d85b9000a019461380191b9a2c5c3c88dcf08a233aa021c23f0b722c5c6b58397014623e2016c00500ca00646e68b171b2201ec04b85b90732065c11f8c26803301940028bbb000a01940238065000a00646b58c99162e17340ff8d91026e30a418387d7223626b418b4019800a01946138b1700f618c421080a30032371c2368c29090e241c1c885cd19d6309c950815d005a373c14c8f10803301940028b1700f6309c318801909a6208c3cb94e30012010c6c8808b95de025a021c4211a5100660328005084201ec31880191b2234a402340198d6a02440328005162e01ec09b8aef072a1e4c3d38a94800b01ec002800b00de19ec35587f11026025ca6784e72b7d0016005806f00f6001404b867b0d5616f419f80b8800b025c06580ad001601bc03d833f17c200141a08a3b00322d52002c5bd0d56001463282390fe211ac02f88012c2618ec1488043192901ee032807b0116374401e8dca811701ec032808b01be37340328c99060e2c5c6c88137012e0e645dd82fd08ee373ca928c268117022c06fc07b015b00f4649408b80f601946e68065184e08fc64c83071776022c03784d30d0651cc3eb87df22360c5c09580ad1872373a056c55126c642d41c884e2811726d4233407b80ca01ec6e8808b00ca309c64c80ad00de2eecbab82fb0c02373c0968cea815b26d4334408b80ca00c46e38b171ad6022c6c88c290806025a045c0311b8e35ac06e806f012e03a46d6407b801601bc03d808b067e00c45688c9117c202b4632407b8116002c037867b0d5600c404b807b067e044405ccc9109da4ba203dc2fb00f502b606f809700f31aac234890704be5262032c0792196019427e802702622a3a03cc0792196019427e8a8080f3432c03284fd09ee01e40328631015a124c86584cb09fa1aac013950d13e501960329467297a2eda032c0e30172055404b806500de03dc6be91290312363a07bc097073203dca338ab081ef019403786ab2196132c4e340e3a8ce2ed206fc4ed012d032e19f8ad0807313e44048569005e007c293810b01ee337401c80e2817b02f4b3a40c38732025a060cd071a06180c67f40bf863a58ba053c1d302bd025e0a280de812b08fc619408d848e0482035c4e70231018e6f38b2d2cea0f1200ac0151961014e0b880c0807f19d497a8f3f2d7100e6151895e801b08fc67c400b801a002a010c69300d5004625a8010801b02ac006400b800e002c4de8033022200e4974401b88c61b12006c007007a0034005835900660444607801a801b020400685d103a50036003803d0b6a00fc0058c0f001a0cb4974867f033e0b2c64e400d8d261774003868d0016149410b8089050a024c061802100a600146948281001a142c3b88ef5034d014e346802b110610dc089825c8057333429384588043106420f401b9286)))) (q (q (ReplayFast.packedGroup 6 0x67400e804102ed067608280d90d561acc3b787f11066201c3ef800703160d443a386830522569c30089090052030c11f81e10ae9066e09b80ac82bb04140cc80d902ba035435580470336201c3a082e5017206740e782b9033f08e411f96a90051067608286ab0d661dbc4078177800e062a0aec199033604140ae817683370664082804702ba05ac285834f0172066c01a812f02d206d421c818a833704140b580b906121ac4285834f01b203547b586b3003a1dbc003926703160a4412a8e668333041401d82ad022f045c092410582564f0c0cc806f0123220cb8a809102090666293812b000e066427c82b327bd06669e1806e8327154492290e7005a02f2069c0d301e5060e48380f682e704240c1415582aa00ea017c0fb19060014017891082c70194483415b80ce51d4265858d09765d3c00241518a4a0904094c4190e35025e1de8096824f0f9404b410989aa025a081c4e1012d03f62848536800b147400240fb8826001207ac523000903be295800481db11bc04b40eb94e242ac4d68028818b18c42ee40b781760e4465e809680ff13e4404405d807e0c5a026c0d502260d4405c404b8612058a01fc309060e031201bc0370c2e04a432840378d1a3f6c3e291290c2e04a4563906701ea33341b0804d006e079c80e8013009600fc369805d09fe21f405b80ef04665202038c095053202ba026cfdb06da185c32685cf01ea19442e8804d021211ea026c3631fb500de290804d006e11fc7fb868d0a4a149c03f819d01f603f40ad91b8806f00f40188029009a007401b8521000a18c409c81350206001c0678309092e08fc09385510d5e04fc3429649037e1cfc3b483ff056a51bcb688e7301d6078c038404d9ff2102c346852102a100de29084210d1a149401b8611032603b45678566806f00dc01e803100521484002801d0aa20ff40b9850d0f821f7404b84a505d100de30b8521084200f401b874b003900de34686c50842177c29096270a4a00141fe803d006200a404b8397006e119c2e882970376420a01bc029012e0e5c1fe84210496029c827936324c61f8401b90550f2e0eccb1b804d07b639ba021c42107ee0ff4002887d0085065e046810d015e17dc0244195827e1d1c067417582ea025a005c00b1dc500a600580288043002c01040c1801603020c7c00b18b100560058014801b002c00640638016018a081c00b020503be00580ee822f002c08b4009801600220a6c00b0299027e005809e823b002c08e40d9801603620c5c00b0335034e00580d28313002cb5a4187801633820c2c00b293905f60058cde82f7002c169417980161c320b9c00b2ae905c600585f282db002c377416b8016101a08dc00b023505a600590a482cf002cb0d4165801622a20b0c00b1159057e00588fc82bb002c4c741578016277a0a7c00b1b0d05260058dc0828f002c6464145801633920a1c00b1b6505060058d62827f002c63741398016304209ac00b1acd04ce0058d788263002c6b74127801625c2092c00b1571048e0058afc8243002c58f411980162cb208ac00b1589044e0058c7e8223002c5e2410d80162f5a084c00b11b5041e0058c1681f3002c61a40f7801630aa079c00b186d03c60058dde81d3002c65140e3801637ca070c00b1af5037e0058d0681bb002c6e240db8016378206ac00b1b4d033e0058cd28197002c5fb40c98016340a062c00b189502e60058cda8167002c65a40b180162b8a057c00b16e102b60058b308153002c5c940998016307a04ac00b168d02360058b5e810f002c589408180162b6203cc00b1745011e0058b08808b002c6d1401d8016001c6588cff001600746f8961b0db100760058cff0016011400e8dbe808b002c6df80451bba3684091933f0f564f1200ec00b0d6201146ee801d012e135406e82cb1bd90116005804700162f44005801d006214844eb812f19620c1c02280af1a51011600580450a4200145958da101920352022c00b16561484002801d13ae08e40378cff036a2f4409780971b7e01146d08123010e1e8c3de8078808b00c456a8d28803b002c0148095001633fc005801d000a1ac4595880d0f7a46d46df401d80161ac4595808113ae026404680450fae176488d8013041204ac00e404580162cac04c808d0102275c295879f0026172c022409980161ac404089d701320d3c3eb911b00261a3410486c50a5604ac00e862a81330c24358938a811b06d4042c529000902060058bd080f3002c8e58dbe80ef17340e593eb04fe234a039c00b186a30cc3018c3680df002c023406b8746041a033c4990009015e07980c48017001c0054055a64a0012027c395012d010e1c09324805336e40c58cf9005217dc6f540398d5605fc2f083d68067133c04b4029964a36e467c86b5009e00a400281b5061230c40198d9d026e025c267808701aa1e8c3d687650e2e06f497340338d6a013c0148005092e33e40da8dd9008627440098039162200ca027ccf90d6201546f3809708de06a46dc4043800e2c9467c8db900862c9467c8d9d026e01543588057009e30c202bcd9d0a420f64012404f9ae6028c6f38005036a075438980970f2a2bba021ccab00aa013c6ec8d290085015606d8bca809f379c6b986b1009e01541fb8e490996027202ac6b110461e5cad78c30809f1ac402a401f803e) (q (ReplayFast.packedGroup 6 0x1acc3ac8309026e0c5c0038045003a180c733807c808b00bc18486b1026e02dc046404386a2039c3a3933b0115006e35888230f5620343b2801b008a010c00c83091ed6010407d801c808b041c06c933f0131010e1a7800f005e18c400c801b0a724e2404286b101de1e7c1ba81fb29724e5a00dc68d003205bc358802f101a1d943de87f10f9a14e431881690a1e143414e83f702ca04540928041069e0d1400d86c50c02010c0148045003a0ffc0758057297214fa022ccf506ea20742cd854880871804538804280830c249338f6b014900ce06a8183022500be0038041006e05c40178239007e00cc0c592aa806700cc020802f049630e400e803f005e0104019824b047200dc02793210c02011418b80d902ce04b40b5404f805e00cc1418028808b05c43a94033800e01040228221004e0024bab861b0bae0bf401b80890046060481e885e805f0104017814f006e03543408007009a456a017c02f2972013a017c041008a546401780210082546401480c305fa00cc32985b5104100ce01480c308fe1514a2a83af20a63bdc019811c805f0104013800905fa142c10b811b00d600bc2a6848503ca1c1a017c041006e151407a802f0a8501ae01b8053006e15140fc80fd08c65532029c1f902c1013e02095190052030c01b81712a1e036411f828a808b010401b810d0d560114018802100a5011603c80490926010401b810d0d56333c08b930e80830324022804101e21ac441187ab030a4cfc0a440418082013c06480f90042011408c8007004e002410b808f036a018c387874f0f464be410493b12dc2026c11c84cb072210fc03580bb0672080a047c0b3008a00d404b80e280c71d9424a81b501ca04a2027c04501920524184803300c5010602281330032038c35586b30eb2013c0648041005202f41458209004217ba020c0190082032400380b301c61a0c35586b30ede0d443a3859f02a5010600e801901c61aac359876f01f20064071800701660104064408d8052011e08180c3008d01b606e806d094d022e047801c80fb08e404f96a90119016634186b1101a569c3b286010c0601643a3406181f6158496585fd0c020a440e24059889a0072029c0a703450096074819102410066012806129120062012c0610032022c02c86b10a7201f404e814100a6066c012408b80fa00dc03080450926006429c85ef00b21ac4a86811880fb016403086b1006e053c09a81490132208c3cb808b010d018600c80590d6200dc04981350292208ca3887d7101a1e5c3a0911b0eca021c08e80991fc20fdc03e802928de0184052c2910e4e007203ec8230fa61e5c03e805f02b5024e02c8019006e1ac429c817b02124822002c9110009011e01680a4803300dc00c813301e200d402c8309029203e408c863d0126010e310801c803302ac02180270012001c0108035003a016401b8d29003204e404c8115020e0ff40da804f0066448a00cc059003a048c00c80ff0fea1fcc38b87970e6258dc02780468247048c09a8141036a00cc2398e7280870164003815101560074088813101ee5a5c14c817902c6048405189ad056e1cfc39d911b0eca1fac10492e70bd6002c0d9804282f304c4055801d00b20d3cb68876b0e8226b414c82b7014604820b1c6012c5103fe00e83fd00b20a6407f93a482a302ac00e802900b21a340a8813101ee0a642fa804b0fea04843a1820e82a301640098007006e00a400e8035004234a40b48179005a26440838451008d02ae0558007006a1a340a840ab80b2048407b86b1006e02ac01480cd826205ec0b1407d80be0334ad7405980fa033c06580370192001c013800900b2047c01081451a52006424b80b9009e12bc3d48795086202c202cc059019e00dc06488230f2e01f406580b12b5e0fdc1fe8241003901f602c8037006a0324065811f019e208c3cb80b10ade1f4c032802900be022c0ad80b880b300dc06480cf0d5e00d408f846d01961ab400e805928aa1c74a9e800d1c190166058807d006e032406786af006a047c236805883471acc3ac8007033902de3eb911b062e08e405b4001881a00020cdc141026e048a0b3c19b01a9031e00e8167018d0686014823f01a5067618b83070119066614d8a6b25b104a6739801c812704a401b8093014104a62108309258e008401a8029047e1a34b148525062e0d3c3aa874f0fda1d949d38349003a0a4409487268127149434692c70126532a015c1050056220a0c1c74701ce023e148825480bf201c0478795047256bc580805e82ef060c098416b816204dc05c4161867203f20aed14b00d5055e07b80ed01f101a61fb806882a7569c071410181c611b406d40cd87fa0072017c0cd0201007e2b086cf005e320cb54866d0cea019c00f4097804200d40a58351012d052e0b88145017f00cc0124097806a05348ad4017829a05c40ab80f301be03541858493004200cc25683c50f4608fc11e823b0eca1ebc36884c9098e054c04b80bf002e5b442ab412f829a05140a382a101b901f603e80ca820b519c037407d8146033a010c199020a008410b946702d500860cc946703320414095816b02ba05dc01a868d092a04dc0b080b1010e04bc293803303160084292879f0a161e1c03e81a70296076c19384c90cee07ac3d8417782ba066c09b80b10d56041406c86b30ede) (ReplayFast.packedGroup 5 0x13e444182171a5211540b083530431001606e8007028e05140c880868007001c001818f02e2002c00280db01c604240769208800b001c00280030016009401f8497029a00e400e800f01da0704059400f821205cc03494e6800b000c00580c9023e051406f80ed021205cca7386010ef20302001c171000e002c000800f0006007401f800507220e9c0c98028800b000400181710d661d6400e806700aa12ec0958505062e04ec11c800505360fdc0148dbd047e01ca007c00100ce05c4003800b090e05ec05a86b3003600cc3ac8013007e003c1c880550046016c52d400f806a00ba001c003001d00d601a80f3015a028c6fd856e806b1aac0ba811d11bd00ce071814902ea03c2017c1770241008e005802900461aac01a8033005d00d601480f7019a0482019c035006605d4043403582ea0262019c6ab005201942b740238016038c07080f3020202b411f80a3005a019448a40138152004c08680950d561fc44198111024a017c02489cd0039004e05380130152092c053811108da061c0628efd28aa4162009c0a9024a01240868095035a1aac31a82428017001c00581970ba24c8430d800101124c6423d827505fa004c57982ee8037038409a813f0bee033a005c00b1872174417e80230052006ca96802f00ca08fc063402f81c204d40ba81308047001c011800a803703cc04c81ad0c021c1c04a401782ae4e6200ac10509f200dc17e850b03f20562007c06701f60812006c70b0209002e0868049022206240ba400180160004065400b80160004057400b8016000405880b9001a003c330814502fa0f12007c00102d61f5c88d800700b9003600089ad0019002e0058021000200d405c81450d5e02fa005c001017200840a58001805e006c005800f000e000402780ac800300cc35886b30eb20c2400d800b000e003c000804d01a6203418b81a100c601b405f8097028d000601986b10612006c0058007001e20343b28075029a000402096d1003a00540308017025d0006358880d0eca499c18486b30eb2006c005831704720104b68823f05620074014871d000202ea020c107017e0262019c6b10036002c003800f101a1d943f88833005e036c07486830085002e010800a801f0114358880d0eca00cc02b81690a4e14940bf829d001e0fdc08a834f0081015e00d81cd27ce0482019c6b1003600d401981cc808b1ac4037801b042e07340058033817e050a007c0070a8e003a00dc06f0d621acc3ac8309003600cc0b380f3021a067c18b403380361ac440687650fe220cc1848045020e001c0268f6b00660072022c007005e0114027c08106a20162022c6b1005e))) (q (ReplayFast.packedGroup 4 0x1400e8029000e003414b816d005a00ac07880f9029202f4084800905321f6439d874f0f9651bc9b18209024e04640e88540801b001c01480030032000401b800d017a046c015823f0006026407b8109006e055c0af8005003a1ab408a9355002e4cb410081fd0c0a0b0c087400d800a0074a82802880131fac3b28005003a000c346804a800f000c346800504a6007401b824b014e1b742ee8071208500163c88003800200140018009000200140338003000e30e40064007800e00140018021001e00c43918721014e01ec14880fb033a00c401487550e9e1f7c3b2857700ca0654070400f814218c4000800500ce000c007801d002600360828007001a220c6948433003d004e0038196801f000400280030bbe0026004800b820a00ea004c4f901ea0562002c00901960014079800701a61a9c08a40098006002401880050042002c61c87210966029c1fb8691033a1d3c3de90988017000c0048031000a125c35780210002007400a80a7006200a42a88007029a00fc926819c8013001c00080030042002c013800909f2220c10b8091027a042c06b80530da6058485e8375010603441728077219209e45dc807f0fce00fc0148237047e0a4491783168017003c0018001001602a2007c001000610840058005024a0d9c057400b820a) (q (ReplayFast.packedGroup 3 0x519c89480a10002519c0018005001e00240768007174a05d45cb40098002519c001800b00122f1a005c001001a519c00286ab00160ab45d480bf0399003e0009467297a2ad40028b9d026e000c5e686ab017e2eaa006c021000600140e681371641000e00080370006519c05040038002519c00680050006003c3588b6b000e2d92007c00d01da000411790ca801b0004a338001007a2acc002811f0612073486584cb17520f140018f0880130ab401d40078186099402340058002519c0aa8000800752f4000c0010006006400280070d1a15645358199053601440ae8ecd1b560bcc008818c800f000c01b80190002) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40071 : (runProg 6 (evenMask 217) (s40071,get4 s40071 0) p40071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h54 h64 h94 h96 h100 h107 h111 h115
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40071 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z7302,(R u1 Z4 1)⟩,⟨Z773,(R (R Z4751 u20 20) u86 86),Z773,Z773⟩,⟨Z1893,(R (R Z5251 u86 86) u100 100),Z1893,Z1893⟩,⟨Z2825,Z6151,Z2825,Z2825⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4051 u20 20) u78 78),Z7801,(R Z189 u100 100)⟩,⟨Z1009,(R Z4868 u107 107),Z1009,Z1009⟩,⟨Z2071,Z5472,Z2071,Z2071⟩,⟨(R u57 Z3030 57),Z6827,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4247 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1228 96),(R Z5013 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5583 u93 93),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3425,Z6960,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z556 28),Z4564,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1692 65),(R (R Z5134 u20 20) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5755 u107 107),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3644,Z7090,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3873,Z7349,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4772 u86 86) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z5284 u86 86) u107 107),Z1924,Z1924⟩,⟨(R u115 Z2862 115),Z6731,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z266,(R Z4099 u78 78),Z266,Z266⟩,⟨Z1049,Z4902,Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z5491,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6885,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4358,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),(R Z5041 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 Z2430 111),(R Z5668 u100 100),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3473,Z7009,Z3473,Z3473⟩⟩,⟨⟨Z585,(R Z4614 u107 107),Z585,Z585⟩,⟨Z1743,(R Z5154 u20 20),Z1743,Z1743⟩,⟨(R u115 Z2656 115),Z5784,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3696,Z7157,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u78 78),Z7508,(R u1 Z40 1)⟩,⟨(R u26 Z884 26),Z4809,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5423 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6756,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4152 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4927 u78 78) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5524 u93 93) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u111 Z3256 111),Z6905,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4400 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5067 u20 20) u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5687 u100 100),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3531,Z7044,Z3531,Z3531⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4666,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1787,(R Z5174 u20 20),Z1787,Z1787⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z5814 u107 107),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3737,Z7198,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,Z7599,(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R Z4846 u100 100),Z945,Z945⟩,⟨(R u71 Z2022 71),(R Z5453 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6786,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4199 u86 86) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4975 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R (R Z5553 u93 93) u107 107),Z2253,Z2253⟩,⟨Z3355,Z6928,Z3355,Z3355⟩⟩,⟨⟨Z525,(R Z4504 u100 100),Z525,Z525⟩,⟨(R u96 Z1586 96),(R Z5101 u20 20),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z5714,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3585,Z7064,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z716 7),Z4731,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5214 u86 86),Z1828,Z1828⟩,⟨Z2731,Z5852,Z2731,Z2731⟩,⟨Z3782,Z7259,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3835,Z7311,(R u1 Z9 1)⟩,⟨(R Z783 u32 32),(R Z4757 u20 20),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1898,(R (R Z5256 u86 86) u100 100),Z1898,Z1898⟩,⟨Z2839,Z6347,Z2839,Z2839⟩⟩,⟨⟨Z194,(R Z4064 u78 78),Z7813,Z194⟩,⟨(R Z1018 u92 92),(R Z4874 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2078 u100 100),(R Z5477 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6857,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4322 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5019 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2295,(R Z5653 u100 100),Z2295,Z2295⟩,⟨Z3443,Z6967,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z562 28),Z4580,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1700 65),(R Z5138 u20 20),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5760 u107 107),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3651,Z7103,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,Z7372,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4777 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5295 u86 86),Z1937,Z1937⟩,⟨Z2866,Z6736,Z2866,Z2866⟩⟩,⟨⟨Z270,(R Z4113 u78 78),Z270,Z270⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4909 u20 20) u78 78) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2151,Z5496,Z2151,Z2151⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6889,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨Z1381,(R Z5051 u78 78),Z1381,Z1381⟩,⟨(R u111 Z2441 111),(R (R Z5672 u100 100) u107 107),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3495,Z7017,Z3495,Z3495⟩⟩,⟨⟨Z594,Z4623,Z594,Z594⟩,⟨Z1756,(R (R Z5158 u20 20) u107 107),Z1756,Z1756⟩,⟨(R u115 Z2660 115),(R Z5789 u107 107),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3712,Z7166,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u86 86),Z7518,(R u65 Z63 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4814 u93 93) u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5428 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z6760,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z319 71),(R Z4163 u20 20),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z4954 u78 78) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u47 47),(R (R Z5529 u93 93) u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4416 u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5072 u20 20) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2489 111),(R Z5692 u100 100),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3547,Z7048,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u93 93),Z4680,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1791 u51 51),(R Z5180 u20 20),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2693 115),Z5822,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3756,Z7210,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u107 107),Z7605,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z952 115),(R Z4850 u107 107),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z2041,Z5458,Z2041,Z2041⟩,⟨(R (R u57 Z2948 57) u58 58),Z6795,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4212 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R (R Z4992 u78 78) u100 100),Z1198,Z1198⟩,⟨Z2257,(R Z5562 u93 93),Z2257,Z2257⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨(R Z543 u107 107),(R Z4520 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1598,(R (R Z5108 u20 20) u93 93),Z1598,Z1598⟩,⟨(R u121 Z2551 121),(R Z5724 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z7070,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),(R Z4736 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,(R Z5220 u86 86),Z1832,Z1832⟩,⟨(R Z2741 u54 54),Z5861,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3799,Z7266,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7325,(R u1 Z15 1)⟩,⟨(R u96 Z794 96),(R Z4761 u20 20),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1903,(R Z5266 u86 86),Z1903,Z1903⟩,⟨Z2853,Z6611,Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4080 u78 78),Z7833,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6864,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4334 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5026 u78 78) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5657 u100 100),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩,⟨⟨(R u28 Z566 28),Z4588,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1712,(R Z5145 u20 20),Z1712,Z1712⟩,⟨(R u115 Z2644 115),Z5766,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3670,Z7114,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7463,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4799 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5301 u86 86),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z6742,Z2878,Z2878⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4121 u20 20) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R (R Z4913 u20 20) u78 78),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),Z5504,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6894,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z453,(R Z4383 u93 93),Z453,Z453⟩,⟨Z1387,(R Z5056 u78 78),Z1387,Z1387⟩,⟨(R u111 (R Z2450 u107 107) 111),(R (R Z5677 u100 100) u107 107),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3503,Z7029,Z3503,Z3503⟩⟩,⟨⟨(R Z598 u92 92),Z4640,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1760 u100 100),(R (R Z5163 u20 20) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2664 115),(R Z5799 u107 107),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3718,Z7175,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,Z7541,(R u65 Z67 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4824 u93 93),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5444 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6767,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4178 u20 20),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4958 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z5539 u93 93),Z2245,Z2245⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨Z503,(R Z4472 u100 100),Z503,Z503⟩,⟨Z1566,(R Z5092 u20 20),Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z5697 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨Z1820,(R Z5188 u20 20),Z1820,Z1820⟩,⟨(R u115 Z2699 115),Z5835,(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3761,Z7222,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4027,Z7641,(R Z164 u20 20)⟩,⟨Z964,(R Z4859 u107 107),Z964,Z964⟩,⟨Z2052,Z5463,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z6801,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4224 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4996 u78 78) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2261,(R Z5570 u93 93),Z2261,Z2261⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩,⟨⟨Z547,Z4545,Z547,Z547⟩,⟨(R u96 Z1640 96),(R (R Z5113 u20 20) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5740,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3606,Z7076,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4742 u78 78) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R (R Z5227 u86 86) u93 93),Z1836,Z1836⟩,⟨Z2758,Z5871,Z2758,Z2758⟩,⟨Z3806,Z7283,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7336,(R u65 Z19 65)⟩,⟨(R u96 Z804 96),(R Z4766 u20 20),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1919,(R Z5276 u86 86),Z1919,Z1919⟩,⟨(R u115 Z2857 115),Z6716,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4091 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4892,Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5486,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u28 Z3081 28),Z6874,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5036 u78 78),Z1341,Z1341⟩,⟨(R u111 Z2336 111),(R (R Z5663 u100 100) u107 107),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3469,Z6988,Z3469,Z3469⟩⟩,⟨⟨Z577,(R Z4596 u107 107),Z577,Z577⟩,⟨Z1726,(R Z5149 u20 20),Z1726,Z1726⟩,⟨(R u115 Z2649 115),Z5772,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3689,Z7147,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7496,(R u1 Z36 1)⟩,⟨Z864,(R Z4804 u107 107),Z864,Z864⟩,⟨(R Z1972 u110 110),(R (R Z5419 u93 93) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2897,Z6748,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4142 u20 20) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4919 u20 20) u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2177,Z5508,Z2177,Z2177⟩,⟨(R Z3233 u64 64),Z6899,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4391 u93 93),Z462,Z462⟩,⟨(R Z1391 u92 92),(R (R Z5062 u20 20) u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,(R Z5681 u100 100),Z2454,Z2454⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩,⟨⟨Z620,Z4651,Z620,Z620⟩,⟨(R Z1764 u100 100),(R Z5169 u20 20),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2678,(R Z5805 u107 107),Z2678,Z2678⟩,⟨Z3729,Z7181,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u100 100),Z7559,(R u65 Z71 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z4841 u100 100),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u71 Z2016 71),(R Z5448 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6773,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4183 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z4964 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,(R Z5547 u93 93),Z2249,Z2249⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨Z517,(R Z4486 u100 100),Z517,Z517⟩,⟨(R Z1578 u32 32),(R Z5096 u20 20),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z5706 u100 100),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨Z1824,(R (R Z5210 u86 86) u100 100),Z1824,Z1824⟩,⟨Z2707,Z5841,Z2707,Z2707⟩,⟨Z3775,Z7229,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z179,Z4042,Z7683,Z179⟩,⟨Z1002,Z4864,Z1002,Z1002⟩,⟨Z2058,Z5467,Z2058,Z2058⟩,⟨Z3018,Z6813,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4240 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1217 96),(R (R Z5001 u78 78) u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2281,(R Z5575 u93 93),Z2281,Z2281⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z552 28),(R Z4555 u107 107),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1663 1),(R (R (R Z5129 u20 20) u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z5750,Z2589,Z2589⟩,⟨Z3613,Z7083,Z3613,Z3613⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4747 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1873,(R (R Z5234 u86 86) u93 93),Z1873,Z1873⟩,⟨(R (R Z2767 u118 118) u125 125),Z6047,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,Z7298,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7303,(R u1 Z5 1)⟩,⟨(R Z779 u32 32),(R Z4753 u20 20),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1894,(R (R Z5252 u86 86) u100 100),Z1894,Z1894⟩,⟨Z2827,Z6155,Z2827,Z2827⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4052 u20 20) u78 78),Z7806,(R Z190 u100 100)⟩,⟨Z1012,(R Z4869 u107 107),Z1012,Z1012⟩,⟨Z2072,(R Z5473 u107 107),Z2072,Z2072⟩,⟨(R u57 Z3031 57),Z6832,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4248 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u86 86),(R Z5014 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5584 u93 93),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3427,Z6963,Z3427,Z3427⟩⟩,⟨⟨Z557,Z4567,Z557,Z557⟩,⟨(R u65 Z1694 65),(R (R Z5135 u20 20) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5757 u107 107),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3645,Z7091,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,Z7363,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4774 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5285 u86 86),Z1925,Z1925⟩,⟨(R u115 Z2863 115),Z6732,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z267,(R Z4100 u78 78),Z267,Z267⟩,⟨Z1062,Z4903,Z1062,Z1062⟩,⟨(R Z2131 u107 107),Z5492,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6886,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4361,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5044 u78 78),Z1358,Z1358⟩,⟨(R u111 Z2431 111),(R Z5669 u100 100),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3475,Z7011,Z3475,Z3475⟩⟩,⟨⟨Z587,(R Z4615 u107 107),Z587,Z587⟩,⟨Z1744,(R Z5155 u20 20),Z1744,Z1744⟩,⟨(R u115 Z2657 115),Z5786,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u20 20),Z7510,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4810,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,(R Z5424 u93 93),Z1977,Z1977⟩,⟨Z2910,Z6757,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4156 u20 20) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4930 u78 78) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5525 u93 93) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u111 Z3257 111),Z6906,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4408 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5069 u20 20) u86 86),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5689 u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3534,Z7045,Z3534,Z3534⟩⟩,⟨⟨(R Z647 u78 78),Z4667,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1788 u51 51),(R Z5175 u20 20),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2690 u20 20) u51 51),(R Z5815 u107 107),(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,⟨Z3738,Z7202,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,Z7600,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z947 115),(R Z4847 u100 100),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5454,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2945 57),Z6788,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4200 u86 86) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R (R Z5556 u93 93) u107 107),Z2254,Z2254⟩,⟨Z3357,Z6931,Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4506 u100 100),Z531,Z531⟩,⟨(R u96 Z1588 96),(R (R (R Z5103 u20 20) u93 93) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z5715,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3586,Z7067,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z719 7),Z4732,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R Z5215 u86 86),Z1829,Z1829⟩,⟨Z2735,Z5857,Z2735,Z2735⟩,⟨Z3783,Z7260,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7313,(R u1 Z12 1)⟩,⟨(R Z784 u32 32),(R Z4758 u20 20),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1899,(R (R Z5257 u86 86) u100 100),Z1899,Z1899⟩,⟨(R Z2848 u51 51),Z6375,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4067 u78 78) u93 93),Z7823,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1020 u92 92),(R Z4875 u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2079 u100 100),(R Z5478 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3048 121),Z6858,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4324 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5020 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R (R Z5654 u100 100) u107 107),Z2313,Z2313⟩,⟨Z3446,Z6970,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z563 28),Z4581,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1701 65),(R (R Z5139 u20 20) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2640 115),Z5761,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3661,Z7105,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7375,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4778 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5296 u86 86),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u115 Z2868 115),Z6737,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z271,(R Z4115 u78 78),Z271,Z271⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4910 u20 20) u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5497,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6890,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z440,Z4368,Z440,Z440⟩,⟨Z1384,(R Z5052 u78 78),Z1384,Z1384⟩,⟨(R u111 Z2443 111),(R (R Z5673 u100 100) u107 107),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3498,Z7021,Z3498,Z3498⟩⟩,⟨⟨(R Z595 u92 92),Z4624,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1757,(R (R Z5159 u20 20) u107 107),Z1757,Z1757⟩,⟨(R u115 Z2661 115),(R Z5793 u107 107),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3713,Z7168,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u86 86),Z7520,(R u65 Z64 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4818 u93 93),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5429 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6764,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4168 u20 20),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4955 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R (R Z5530 u93 93) u100 100),Z2242,Z2242⟩,⟨Z3319,Z6912,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4419 u93 93),Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R Z5088 u20 20) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2498,(R Z5694 u100 100),Z2498,Z2498⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨Z653,Z4684,Z653,Z653⟩,⟨(R u115 Z1803 115),(R Z5181 u20 20),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2694 115),Z5825,(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3758,Z7214,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4019,Z7607,Z141⟩,⟨(R u115 Z956 115),Z4853,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z2042,Z5460,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6798,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4215 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z4993 u78 78) u100 100) u107 107),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2258,(R Z5564 u93 93),Z2258,Z2258⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩,⟨⟨(R Z544 u107 107),Z4524,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1605 u93 93),(R (R Z5109 u20 20) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2560,Z5730,Z2560,Z2560⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4737 u78 78) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1833,(R Z5221 u86 86),Z1833,Z1833⟩,⟨(R Z2743 u54 54),Z5862,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3800,Z7267,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,Z7326,(R u1 Z16 1)⟩,⟨(R u96 Z801 96),(R Z4762 u20 20),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1905,(R Z5267 u86 86),Z1905,Z1905⟩,⟨Z2854,Z6695,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4082 u78 78),Z7844,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1024,Z4887,Z1024,Z1024⟩,⟨(R u57 Z2086 57),Z5482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6865,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R Z4336 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z5027 u78 78) u107 107),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R Z2320 u46 46),(R Z5659 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3455,Z6978,Z3455,Z3455⟩⟩,⟨⟨Z573,(R Z4592 u107 107),Z573,Z573⟩,⟨Z1715,(R Z5146 u20 20),Z1715,Z1715⟩,⟨(R u115 Z2645 115),Z5768,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3674,Z7124,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7466,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4801 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z5308 u86 86),Z1951,Z1951⟩,⟨Z2884,Z6743,Z2884,Z2884⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4124 u20 20) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1088,(R (R Z4914 u20 20) u78 78),Z1088,Z1088⟩,⟨Z2164,Z5505,Z2164,Z2164⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z6895,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4384 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1388 u92 92),(R (R Z5058 u20 20) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 Z2451 111),(R (R Z5678 u100 100) u107 107),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3505,Z7030,Z3505,Z3505⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨(R Z1761 u100 100),(R (R Z5164 u20 20) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u115 Z2665 115),(R Z5800 u107 107),(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3719,Z7176,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,Z7542,(R u65 Z68 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4838 u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z5445 u100 100) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6768,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4179 u20 20),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4959 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,(R Z5540 u93 93),Z2246,Z2246⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨Z509,(R Z4476 u100 100),Z509,Z509⟩,⟨(R Z1574 u32 32),(R (R Z5093 u20 20) u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2515 57),(R Z5702 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4712,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1821,(R Z5190 u20 20),Z1821,Z1821⟩,⟨(R u115 Z2701 115),Z5836,(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3762,Z7223,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4028,Z7659,(R Z165 u20 20)⟩,⟨Z997,Z4860,Z997,Z997⟩,⟨Z2053,(R Z5464 u107 107),Z2053,Z2053⟩,⟨(R u121 Z2962 121),Z6807,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4227 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4998 u78 78) u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2262,(R Z5571 u93 93),Z2262,Z2262⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩,⟨⟨Z548,Z4547,Z548,Z548⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5114 u20 20) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5741,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3609,Z7077,Z3609,Z3609⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4743 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1837,(R (R Z5228 u86 86) u93 93),Z1837,Z1837⟩,⟨Z2761,Z5872,Z2761,Z2761⟩,⟨Z3808,Z7293,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7339,(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R Z4767 u20 20),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1920,(R (R Z5278 u86 86) u107 107),Z1920,Z1920⟩,⟨(R u115 Z2858 115),Z6723,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z247,(R Z4092 u78 78),Z247,Z247⟩,⟨Z1038,Z4893,Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z5487,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u28 Z3091 28),Z6876,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),(R Z5038 u78 78),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2339,(R Z5664 u100 100),Z2339,Z2339⟩,⟨Z3470,Z6990,Z3470,Z3470⟩⟩,⟨⟨Z579,(R Z4600 u107 107),Z579,Z579⟩,⟨Z1728,(R Z5150 u20 20),Z1728,Z1728⟩,⟨(R u115 Z2651 115),Z5776,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3690,Z7152,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7499,(R u1 Z37 1)⟩,⟨(R u26 Z869 26),Z4805,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1973 u118 118),(R Z5420 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6749,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4144 u20 20) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z4920 u20 20) u78 78),Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5521 u93 93) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6900,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z470,(R Z4392 u93 93),Z470,Z470⟩,⟨(R Z1392 u92 92),(R (R Z5063 u20 20) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2472,(R Z5683 u100 100),Z2472,Z2472⟩,⟨Z3527,Z7040,Z3527,Z3527⟩⟩,⟨⟨Z621,Z4652,Z621,Z621⟩,⟨Z1765,(R Z5170 u20 20),Z1765,Z1765⟩,⟨Z2680,(R Z5806 u107 107),Z2680,Z2680⟩,⟨Z3730,Z7184,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4004 u100 100),Z7562,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z4842 u100 100),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5450 u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2941 57),Z6775,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z4965 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R Z5549 u93 93),Z2250,Z2250⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z518,(R Z4488 u100 100),Z518,Z518⟩,⟨Z1579,(R Z5098 u20 20),Z1579,Z1579⟩,⟨(R u121 Z2538 121),(R Z5707 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3581,Z7061,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z707 7),Z4722,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5211 u86 86),Z1825,Z1825⟩,⟨Z2710,Z5842,Z2710,Z2710⟩,⟨Z3776,Z7233,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z181,Z4044,Z7708,Z181⟩,⟨Z1003,Z4865,Z1003,Z1003⟩,⟨Z2059,Z5469,Z2059,Z2059⟩,⟨(R u57 Z3019 57),Z6818,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4244 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1225 96),(R Z5005 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2284,(R Z5576 u93 93),Z2284,Z2284⟩,⟨Z3415,Z6955,Z3415,Z3415⟩⟩,⟨⟨Z553,(R Z4556 u107 107),Z553,Z553⟩,⟨(R u1 Z1666 1),(R (R Z5130 u20 20) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z5752,Z2590,Z2590⟩,⟨Z3620,Z7084,Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z4748 u78 78),Z758,Z758⟩,⟨Z1876,(R (R Z5248 u86 86) u100 100),Z1876,Z1876⟩,⟨(R (R Z2769 u118 118) u125 125),Z6083,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,Z7299,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7308,(R u1 Z6 1)⟩,⟨Z780,(R (R Z4754 u20 20) u93 93),Z780,Z780⟩,⟨Z1895,(R (R Z5254 u86 86) u100 100),Z1895,Z1895⟩,⟨Z2828,Z6307,Z2828,Z2828⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4055 u78 78) u86 86),Z7808,(R Z191 u100 100)⟩,⟨Z1015,(R Z4870 u107 107),Z1015,Z1015⟩,⟨Z2076,(R Z5474 u107 107),Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z6833,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4315 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5015 u78 78),Z1235,Z1235⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5585 u93 93),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z558 28),Z4568,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1695 65),(R (R Z5136 u20 20) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u122 122),(R Z5758 u107 107),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3647,Z7094,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,Z7366,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4775 u86 86) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5289 u86 86),Z1928,Z1928⟩,⟨(R u115 Z2864 115),Z6733,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z268,(R Z4108 u78 78),Z268,Z268⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z4904 u20 20) u78 78) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6887,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5045 u78 78),Z1378,Z1378⟩,⟨(R u111 Z2435 111),(R Z5670 u100 100),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3489,Z7012,Z3489,Z3489⟩⟩,⟨⟨Z590,(R Z4616 u107 107),Z590,Z590⟩,⟨Z1746,(R Z5156 u20 20),Z1746,Z1746⟩,⟨(R u115 Z2658 115),Z5787,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3708,Z7159,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3979 u20 20),Z7515,(R u1 Z44 1)⟩,⟨Z894,Z4811,Z894,Z894⟩,⟨(R u7 Z1981 7),(R Z5425 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z6758,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z317 7),(R Z4160 u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z4935 u78 78) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R (R Z5526 u93 93) u100 100),Z2198,Z2198⟩,⟨(R (R Z3259 u125 125) u128 128),Z6908,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4412 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R (R Z5070 u20 20) u86 86),Z1461,Z1461⟩,⟨(R u111 Z2485 111),(R Z5690 u100 100),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3545,Z7046,Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4668,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1789 u51 51),(R Z5176 u20 20),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R (R Z2691 u20 20) u51 51),(R Z5816 u107 107),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3739,Z7206,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4014 u107 107),Z7603,(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R Z4848 u100 100),Z948,Z948⟩,⟨Z2030,Z5456,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6789,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4206 u86 86) u100 100),Z334,Z334⟩,⟨Z1182,(R (R Z4978 u78 78) u93 93),Z1182,Z1182⟩,⟨Z2255,(R (R Z5557 u93 93) u107 107),Z2255,Z2255⟩,⟨Z3359,Z6932,Z3359,Z3359⟩⟩,⟨⟨Z540,(R Z4508 u100 100),Z540,Z540⟩,⟨(R u96 Z1589 96),(R (R Z5105 u20 20) u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z5718 u107 107),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3589,Z7068,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4733 u20 20) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z5216 u86 86),Z1830,Z1830⟩,⟨Z2738,Z5858,Z2738,Z2738⟩,⟨Z3793,Z7263,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7316,(R u1 Z13 1)⟩,⟨(R u96 Z790 96),(R (R Z4759 u20 20) u107 107),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1900,(R (R Z5259 u86 86) u107 107),Z1900,Z1900⟩,⟨(R Z2850 u51 51),Z6383,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4068 u78 78) u93 93),Z7825,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1021 u92 92),Z4877,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2081 u100 100),(R Z5479 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6859,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨Z386,Z4331,Z386,Z386⟩,⟨(R u121 Z1276 121),(R (R Z5021 u78 78) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5655 u100 100),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3447,Z6973,Z3447,Z3447⟩⟩,⟨⟨Z564,Z4583,Z564,Z564⟩,⟨(R u65 Z1703 65),(R Z5141 u20 20),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2642 115),Z5762,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3663,Z7106,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7393,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4782 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5297 u86 86),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u115 Z2869 115),Z6740,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨Z286,(R Z4116 u78 78),Z286,Z286⟩,⟨Z1077,(R (R Z4911 u20 20) u78 78),Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),Z5498,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6892,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4375 u93 93) u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1385,(R Z5054 u78 78),Z1385,Z1385⟩,⟨(R u111 (R Z2448 u107 107) 111),(R (R Z5674 u100 100) u107 107),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3500,Z7023,Z3500,Z3500⟩⟩,⟨⟨(R Z596 u92 92),Z4628,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1758,(R (R Z5161 u20 20) u107 107),Z1758,Z1758⟩,⟨(R u115 Z2662 115),(R Z5794 u107 107),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3715,Z7173,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u86 86),Z7539,(R u65 Z65 65)⟩,⟨(R Z913 u86 86),(R Z4820 u93 93),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1993 7),(R Z5430 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6765,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4956 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R (R Z5531 u93 93) u100 100),Z2243,Z2243⟩,⟨Z3321,Z6916,Z3321,Z3321⟩⟩,⟨⟨Z499,(R Z4420 u93 93),Z499,Z499⟩,⟨(R Z1472 u30 30),(R (R Z5090 u20 20) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5695 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3551,Z7052,Z3551,Z3551⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5182 u20 20),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u115 Z2696 115),Z5826,(R u115 Z2696 115),(R u115 Z2696 115)⟩,⟨Z3759,Z7220,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4020,Z7613,(R Z162 u20 20)⟩,⟨(R u115 Z958 115),Z4857,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2044,Z5461,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4216 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4994 u78 78) u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2259,(R Z5565 u93 93),Z2259,Z2259⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),Z4528,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5111 u20 20) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2563,Z5735,Z2563,Z2563⟩,⟨Z3595,Z7074,Z3595,Z3595⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4739 u78 78) u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1834,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1834,Z1834⟩,⟨(R Z2744 u54 54),Z5869,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3801,Z7273,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7328,(R u1 Z17 1)⟩,⟨Z802,(R Z4764 u20 20),Z802,Z802⟩,⟨Z1911,(R (R Z5268 u86 86) u107 107),Z1911,Z1911⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,Z4888,Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z5484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,Z6867,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5033 u78 78),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u111 Z2332 111),(R Z5660 u100 100),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩,⟨⟨Z574,(R Z4594 u107 107),Z574,Z574⟩,⟨Z1723,(R Z5147 u20 20),Z1723,Z1723⟩,⟨(R u115 Z2646 115),Z5770,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3675,Z7145,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7469,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4802,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,(R Z5310 u86 86),Z1963,Z1963⟩,⟨Z2885,Z6744,Z2885,Z2885⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4130 u20 20),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4915 u20 20) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2166,Z5506,Z2166,Z2166⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4387 u93 93) u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1389 u92 92),(R (R (R Z5059 u20 20) u86 86) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 (R Z2452 u107 107) 111),(R (R Z5679 u100 100) u107 107),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3506,Z7032,Z3506,Z3506⟩⟩,⟨⟨Z609,Z4644,Z609,Z609⟩,⟨(R Z1762 u100 100),(R Z5165 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,(R Z5801 u107 107),Z2666,Z2666⟩,⟨Z3722,Z7177,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u93 93),Z7546,(R u65 Z69 65)⟩,⟨Z917,(R Z4839 u100 100),Z917,Z917⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5446 u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2938 57),Z6770,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4181 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4962 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R Z5541 u93 93),Z2247,Z2247⟩,⟨Z3328,Z6921,Z3328,Z3328⟩⟩,⟨⟨Z514,(R (R Z4480 u100 100) u107 107),Z514,Z514⟩,⟨(R Z1576 u32 32),(R Z5094 u20 20),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2516 57),(R Z5703 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4715,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,(R Z5191 u20 20),Z1822,Z1822⟩,⟨Z2703,Z5837,Z2703,Z2703⟩,⟨Z3763,Z7225,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4036,Z7661,(R Z166 u20 20)⟩,⟨Z999,Z4861,Z999,Z999⟩,⟨Z2054,Z5465,Z2054,Z2054⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4228 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1213 96),(R (R Z4999 u78 78) u100 100),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2268,(R Z5573 u93 93),Z2268,Z2268⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z549 28),Z4548,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5127 u20 20) u100 100),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5742,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,Z7078,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z4744 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,(R (R Z5231 u86 86) u93 93),Z1838,Z1838⟩,⟨Z2764,Z5975,Z2764,Z2764⟩,⟨Z3809,Z7294,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7345,(R u65 Z21 65)⟩,⟨Z811,(R Z4769 u86 86),Z811,Z811⟩,⟨Z1921,(R (R Z5282 u86 86) u107 107),Z1921,Z1921⟩,⟨Z2859,Z6725,Z2859,Z2859⟩⟩,⟨⟨Z263,(R Z4095 u78 78),Z263,Z263⟩,⟨Z1044,Z4899,Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5488,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6879,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),(R Z5039 u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5665 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z6991,Z3471,Z3471⟩⟩,⟨⟨Z581,(R Z4608 u107 107),Z581,Z581⟩,⟨Z1729,(R Z5151 u20 20),Z1729,Z1729⟩,⟨(R u115 Z2652 115),Z5777,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3691,Z7153,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u78 78),Z7505,(R u1 Z38 1)⟩,⟨(R u26 Z881 26),Z4806,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5421 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6752,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4148 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z4922 u78 78) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5522 u93 93) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u111 Z3254 111),Z6901,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z481,(R Z4396 u93 93),Z481,Z481⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R (R Z5064 u20 20) u86 86) u107 107),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5684 u100 100),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3528,Z7041,Z3528,Z3528⟩⟩,⟨⟨Z625,Z4660,Z625,Z625⟩,⟨Z1767,(R Z5171 u20 20),Z1767,Z1767⟩,⟨Z2683,(R Z5811 u107 107),Z2683,Z2683⟩,⟨Z3733,Z7186,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,Z7569,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z4843 u100 100),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u71 Z2019 71),(R Z5451 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6777,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4188 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2251,(R Z5550 u93 93),Z2251,Z2251⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4492 u100 100),Z519,Z519⟩,⟨(R u96 Z1584 96),(R Z5099 u20 20),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2541 121),(R Z5708 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3582,Z7062,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z710 7),Z4724,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,(R Z5212 u86 86),Z1826,Z1826⟩,⟨(R Z2718 u100 100),Z5848,(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3778,Z7241,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z184,Z4046,Z7798,Z184⟩,⟨Z1006,Z4866,Z1006,Z1006⟩,⟨Z2064,Z5470,Z2064,Z2064⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4245 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1226 96),(R Z5010 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2287,(R Z5581 u93 93),Z2287,Z2287⟩,⟨Z3422,Z6957,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z554 28),Z4559,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1672 1),(R (R Z5131 u20 20) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z5753 u107 107),Z2596,Z2596⟩,⟨Z3633,Z7086,Z3633,Z3633⟩⟩,⟨⟨Z762,(R Z4749 u78 78),Z762,Z762⟩,⟨Z1879,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1879,Z1879⟩,⟨(R (R Z2770 u118 118) u125 125),Z6095,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,Z7300,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7309,(R u1 Z7 1)⟩,⟨(R Z782 u32 32),(R (R Z4756 u20 20) u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,(R (R Z5255 u86 86) u100 100),Z1897,Z1897⟩,⟨Z2833,Z6331,Z2833,Z2833⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4056 u78 78) u86 86),Z7810,(R Z192 u100 100)⟩,⟨(R Z1017 u92 92),(R Z4873 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2077 u100 100),(R Z5475 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4316 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5018 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2294 u100 100),(R Z5586 u93 93),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3430,Z6966,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z560 28),Z4576,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1698 65),(R (R Z5137 u20 20) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5759 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3649,Z7100,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,Z7368,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4776 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z5290 u86 86),Z1931,Z1931⟩,⟨Z2865,Z6734,Z2865,Z2865⟩⟩,⟨⟨Z269,(R Z4112 u78 78),Z269,Z269⟩,⟨(R Z1072 u86 86),(R (R Z4906 u20 20) u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,Z5495,Z2145,Z2145⟩,⟨(R (R Z3121 u92 92) u122 122),Z6888,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5046 u78 78),Z1379,Z1379⟩,⟨(R u111 Z2437 111),(R Z5671 u100 100),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3491,Z7014,Z3491,Z3491⟩⟩,⟨⟨(R Z593 u92 92),(R Z4620 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1755,(R (R Z5157 u20 20) u107 107),Z1755,Z1755⟩,⟨(R u115 Z2659 115),Z5788,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3710,Z7163,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u20 20),Z7516,(R u65 Z62 65)⟩,⟨Z906,Z4812,Z906,Z906⟩,⟨(R u7 Z1984 7),(R Z5427 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z6759,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u20 20),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z4952 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u47 47),(R (R Z5528 u93 93) u100 100),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4415 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,(R (R Z5071 u20 20) u86 86),Z1464,Z1464⟩,⟨(R u111 Z2487 111),(R Z5691 u100 100),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4670,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1790 u51 51),(R Z5177 u20 20),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R Z2692 u20 20),Z5821,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3741,Z7208,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4015 u107 107),Z7604,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z950 115),Z4849,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z2038,Z5457,Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4208 u86 86) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R (R Z4991 u78 78) u100 100),Z1186,Z1186⟩,⟨Z2256,(R Z5560 u93 93),Z2256,Z2256⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨(R Z541 u107 107),Z4516,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1597,(R (R (R Z5106 u20 20) u93 93) u107 107),Z1597,Z1597⟩,⟨(R u121 Z2550 121),(R Z5723 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4734 u78 78) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z5219 u86 86),Z1831,Z1831⟩,⟨(R Z2740 u54 54),Z5860,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3795,Z7265,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7320,(R u1 Z14 1)⟩,⟨Z791,(R Z4760 u20 20),Z791,Z791⟩,⟨Z1902,(R Z5265 u86 86),Z1902,Z1902⟩,⟨(R u115 Z2852 115),Z6395,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4076 u78 78) u100 100),Z7828,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1022 u92 92),Z4880,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2082 u100 100),(R Z5480 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3057 121),Z6861,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5022 u78 78) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5656 u100 100),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z565 28),Z4584,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1704 65),(R Z5142 u20 20),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2643 115),Z5765,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3665,Z7111,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7461,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4783 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5300 u86 86),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2875,Z6741,Z2875,Z2875⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4120 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1079,(R (R (R Z4912 u20 20) u78 78) u107 107),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),Z5503,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6893,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4376 u93 93) u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1386,(R Z5055 u78 78),Z1386,Z1386⟩,⟨(R u111 (R Z2449 u107 107) 111),(R (R Z5676 u100 100) u107 107),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3501,Z7027,Z3501,Z3501⟩⟩,⟨⟨(R Z597 u92 92),Z4636,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1759 u100 100),(R (R Z5162 u20 20) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u115 Z2663 115),(R Z5796 u107 107),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3716,Z7174,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,Z7540,(R u65 Z66 65)⟩,⟨(R Z914 u90 90),(R Z4822 u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1996 7),(R Z5443 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2927 u118 118),Z6766,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4177 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z4957 u78 78) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R Z5538 u93 93),Z2244,Z2244⟩,⟨Z3322,Z6918,Z3322,Z3322⟩⟩,⟨⟨Z500,(R Z4469 u100 100),Z500,Z500⟩,⟨Z1553,(R Z5091 u20 20),Z1553,Z1553⟩,⟨Z2507,(R Z5696 u100 100),Z2507,Z2507⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩,⟨⟨Z657,Z4687,Z657,Z657⟩,⟨Z1819,(R Z5187 u20 20),Z1819,Z1819⟩,⟨(R u115 Z2697 115),Z5833,(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3760,Z7221,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,Z4023,Z7639,Z163⟩,⟨(R u115 Z961 115),Z4858,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2047,Z5462,Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z6800,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4220 u86 86) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R (R Z4995 u78 78) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2260,(R Z5566 u93 93),Z2260,Z2260⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩,⟨⟨Z546,Z4544,Z546,Z546⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5112 u20 20) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2576,Z5736,Z2576,Z2576⟩,⟨Z3596,Z7075,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z4740 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,(R (R Z5224 u86 86) u93 93),Z1835,Z1835⟩,⟨Z2757,Z5870,Z2757,Z2757⟩,⟨Z3805,Z7278,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7334,(R u1 Z18 1)⟩,⟨(R u96 Z803 96),(R Z4765 u20 20),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1914,(R Z5275 u86 86),Z1914,Z1914⟩,⟨(R u115 Z2856 115),Z6715,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4088 u78 78) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,Z4891,Z1028,Z1028⟩,⟨(R u57 Z2095 57),Z5485,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u28 Z3080 28),Z6869,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5034 u78 78),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u111 Z2334 111),(R Z5661 u100 100),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3458,Z6985,Z3458,Z3458⟩⟩,⟨⟨Z576,(R Z4595 u107 107),Z576,Z576⟩,⟨Z1724,(R (R Z5148 u20 20) u107 107),Z1724,Z1724⟩,⟨(R u115 Z2647 115),Z5771,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3677,Z7146,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7479,Z35⟩,⟨Z859,Z4803,Z859,Z859⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5312 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2888,Z6746,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4136 u20 20) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4918 u20 20) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2171,Z5507,Z2171,Z2171⟩,⟨(R (R Z3232 u47 47) u64 64),Z6897,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4388 u93 93) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1390 u92 92),(R (R (R Z5061 u20 20) u86 86) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R Z5680 u100 100),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩,⟨⟨Z615,Z4648,Z615,Z615⟩,⟨Z1763,(R Z5166 u20 20),Z1763,Z1763⟩,⟨Z2677,(R Z5804 u107 107),Z2677,Z2677⟩,⟨Z3727,Z7179,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u93 93),Z7547,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z4840 u100 100) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5447 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6772,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z4963 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z5544 u93 93),Z2248,Z2248⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨Z515,(R Z4484 u100 100),Z515,Z515⟩,⟨(R Z1577 u32 32),(R Z5095 u20 20),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2530 u51 51),(R Z5705 u100 100),(R Z2530 u51 51),(R Z2530 u51 51)⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4716,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1823,(R Z5192 u20 20),Z1823,Z1823⟩,⟨Z2705,Z5840,Z2705,Z2705⟩,⟨Z3773,Z7226,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z178,Z4040,Z7662,Z178⟩,⟨Z1000,Z4862,Z1000,Z1000⟩,⟨Z2055,Z5466,Z2055,Z2055⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6811,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4232 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1215,(R (R Z5000 u78 78) u100 100),Z1215,Z1215⟩,⟨Z2280,(R Z5574 u93 93),Z2280,Z2280⟩,⟨Z3390,Z6951,Z3390,Z3390⟩⟩,⟨⟨Z551,(R Z4554 u107 107),Z551,Z551⟩,⟨Z1659,(R (R Z5128 u20 20) u100 100),Z1659,Z1659⟩,⟨(R (R Z2586 u54 54) u58 58),Z5748,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3611,Z7081,Z3611,Z3611⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4745 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1871,(R (R Z5233 u86 86) u93 93),Z1871,Z1871⟩,⟨(R (R Z2766 u118 118) u125 125),Z6031,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3818,Z7295,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7346,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z4770 u86 86) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,(R (R Z5283 u86 86) u107 107),Z1923,Z1923⟩,⟨Z2860,Z6726,Z2860,Z2860⟩⟩,⟨⟨Z264,(R Z4096 u78 78),Z264,Z264⟩,⟨Z1046,Z4901,Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z5490,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,Z6884,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1348 28),(R Z5040 u78 78),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u111 Z2429 111),(R Z5666 u100 100),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3472,Z7001,Z3472,Z3472⟩⟩,⟨⟨Z583,(R Z4612 u107 107),Z583,Z583⟩,⟨Z1736,(R Z5153 u20 20),Z1736,Z1736⟩,⟨(R u115 Z2655 115),Z5778,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3694,Z7154,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3975 u78 78),Z7506,(R u1 Z39 1)⟩,⟨(R u26 Z882 26),Z4807,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5422 u93 93) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6753,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u20 20),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3255,Z6904,Z3255,Z3255⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4399 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5066 u20 20) u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5685 u100 100),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩,⟨⟨Z638,Z4664,Z638,Z638⟩,⟨Z1770,(R Z5172 u20 20),Z1770,Z1770⟩,⟨(R (R Z2688 u20 20) u51 51),(R Z5812 u107 107),(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3735,Z7197,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,Z7598,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u51 51),(R Z4845 u100 100),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5452 u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2943 57),Z6785,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4196 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z4972 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,(R (R Z5551 u93 93) u107 107),Z2252,Z2252⟩,⟨Z3353,Z6927,Z3353,Z3353⟩⟩,⟨⟨Z522,(R Z4500 u100 100),Z522,Z522⟩,⟨(R u96 Z1585 96),(R Z5100 u20 20),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2542 121),Z5710,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3583,Z7063,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z713 7),Z4729,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R (R Z5213 u86 86) u107 107),Z1827,Z1827⟩,⟨Z2719,Z5850,Z2719,Z2719⟩,⟨Z3780,Z7244,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z188,Z4048,Z7799,Z188⟩,⟨Z1008,Z4867,Z1008,Z1008⟩,⟨Z2070,Z5471,Z2070,Z2070⟩,⟨(R u57 Z3022 57),Z6825,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4246 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,(R (R Z5012 u78 78) u107 107),Z1227,Z1227⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5582 u93 93),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3424,Z6959,Z3424,Z3424⟩⟩,⟨⟨Z555,Z4560,Z555,Z555⟩,⟨(R u65 Z1689 65),(R (R Z5132 u20 20) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5754 u107 107),Z2602,Z2602⟩,⟨Z3642,Z7088,Z3642,Z3642⟩⟩,⟨⟨Z771,(R Z4750 u78 78),Z771,Z771⟩,⟨Z1885,(R (R Z5250 u86 86) u100 100),Z1885,Z1885⟩,⟨(R Z2771 u125 125),Z6115,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3826,Z7301,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40071 ok40071)
