import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 6272640672762163413028) (lf 90117)) (node (lf 123705863938193) (lf 139646433034264) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362477601) (lf 128656551526476) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683))) (node (node (lf 79174032212100) (lf 3162479) (lf 8781532989073698357310) (lf 79174032212100)) (node (lf 127005338443943) (lf 8265006121918684200988) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 8265096213702441074752) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7305649318299359805448) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 810740300963545128) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 139649252048936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 9150666036628746534988) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 7305604284502109274124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5972893717) (lf 10469212184) (lf 5972893717) (lf 5972893717)) (node (lf 837768498751226002) (lf 105565196386356) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106603593) (lf 9150666053121420951658) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783935) (lf 7969714098252183502870) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1138823) (lf 3522881) (lf 7969849213937586257956) (lf 1138823)) (node (lf 15235063971) (lf 1008923970718318616) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 131955757547606) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 7969624018563054534664) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 8781623064364780814404) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 8486421093999130017820) (lf 3288670217) (lf 3288670217)) (node (lf 129206509478091) (lf 1117004865827602504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458493610) (lf 7969759126551875895304) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013707411) (lf 12886007872) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 8412670153098246389800) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 9150611997831264501844) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 7674638245168773726220) (lf 16174948529) (lf 16174948529))) (node (node (lf 12550627475) (lf 1116985074618007576) (lf 12550627475) (lf 12550627475)) (node (lf 8120606745) (lf 1116991671688036404) (lf 8120606745) (lf 8120606745)) (node (lf 53332287234073) (lf 1103490769752735756) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 7305766419586253045782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7969849215037097885734) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1117021358502264856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 5682272789415183171592) (lf 15504007367) (lf 15504007367))) (node (node (lf 647185) (lf 9060286475) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 8634085118581622439964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 1080987063388209224) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574827) (lf 7674728314962298044424) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626117) (lf 15704580202) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491191824) (lf 105564659515436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 8855473100950141190230) (lf 14430134419) (lf 14430134419)) (node (lf 1108019663920054450) (lf 7674521155976508391444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87971467526284) (lf 589848) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161633435) (lf 1103478676466827296) (lf 14161633435) (lf 14161633435)) (node (lf 3490073) (lf 7231844337501482516506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 581639) (lf 3490145) (lf 8781541985277836836906) (lf 581639)) (node (lf 6641602578041397330052) (lf 105563585773596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 9150539925943575281722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175128805) (lf 7231817306008113594376) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695879) (lf 125353654517784) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 7822230227550390878248) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8634031101774372962380) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 7010429357724455305228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777031044749778950) (lf 1117004866834595916) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 132503030800529) (lf 8486421102795223040044) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7969786154746709934100) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302679) (lf 963875879145439256) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 139650862661696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1761487) (lf 1103489671985922086) (lf 1761487) (lf 1761487)) (node (lf 3309863) (lf 7674638256163890004000) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 7969741127546529169444) (lf 155659)) (node (lf 1008894837821505680) (lf 1026932871938015256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12953567408) (lf 117661971955796) (lf 12953567408) (lf 12953567408)) (node (lf 15504023779) (lf 5534653800828964536328) (lf 15504023779) (lf 15504023779))) (node (node (lf 92368641532036) (lf 3342703) (lf 7674755366246876266558) (lf 92368641532036)) (node (lf 1035923583082487942) (lf 8855301932278463594524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933703852041) (lf 8634085138372831739968) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545428901930) (lf 6272640657369000624136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 954855489039663144) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 7896071247040891846696) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 8486466160781729382484) (lf 62127843418185) (lf 62127843418185)) (node (lf 202317723713584) (lf 6125039685380314759180) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5972893705) (lf 1035913683047514136) (lf 5972893705) (lf 5972893705)) (node (lf 3557072917) (lf 117659824472116) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1103472077786349576) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 6494001593950499291158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7969876235535350530084) (lf 1204363)) (node (lf 12013887651) (lf 1117010363385823256) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 5903624711100845686792) (lf 15369789637) (lf 15369789637))) (node (node (lf 112710479126669) (lf 3506553) (lf 8781623070961850581072) (lf 112710479126669)) (node (lf 97318121824393) (lf 9371864809538799108124) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198019) (lf 1026937269984591944) (lf 13893198019) (lf 13893198019)) (node (lf 15906726117) (lf 7453277314084833198088) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 1105992) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8855446054063609479208) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 9150621005030519259220) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 954857684640038936) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120508441) (lf 8265096207105371308084) (lf 8120508441) (lf 8120508441)) (node (lf 136903762043093) (lf 1103472078591655956) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 8781505945485701529622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 7969876236634862157862) (lf 11074084997)) (node (lf 99517145063587) (lf 6641584557038233780252) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182341) (lf 139653681234026) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 6272568599774962565128) (lf 16040911015) (lf 16040911015))) (node (node (lf 647215) (lf 94567060045848) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 8486529180390187106332) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 1053968763756265544) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 8781541966586139164680) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 810733704834072708) (lf 17046757502) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385285) (lf 8855464099248444571744) (lf 5973385285) (lf 5973385285)) (node (lf 2007221) (lf 7231817312605183361044) (lf 2007221) (lf 2007221))) (node (node (lf 4228128799) (lf 15033171992) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 136351925076026) (lf 104466155454618) (lf 104466155454618)) (node (lf 794653) (lf 1103496268653133856) (lf 794653) (lf 794653)) (node (lf 3293467) (lf 7969849208440028119066) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3424613) (lf 8781505959779352690736) (lf 1630343)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 9371954898024021098554) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128745) (lf 6125039683181291503624) (lf 16175128745) (lf 16175128745))) (node (node (lf 7600842271574581133446) (lf 131950455947288) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 102265856147496) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 7674512144379207122956) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117657878806662) (lf 1026938371845161046) (lf 117657878806662) (lf 117657878806662)) (node (lf 8855234388183685070992) (lf 8412670155297269645356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748167) (lf 9371981942711529554020) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161176) (lf 7305793440084505690132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 35736342732825) (lf 1080969471201902616) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551866543) (lf 15033172040) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089119) (lf 1103490771766001706) (lf 2089119) (lf 2089119)) (node (lf 3244331) (lf 7305766425083811184672) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 7010555471708161441828) (lf 548883)) (node (lf 1008911880453062800) (lf 1144026463994478616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1597507) (lf 128657088397396) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 6124949611188743929864) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3457393) (lf 8781587032269226901566) (lf 614411)) (node (lf 2751782949) (lf 954848888547246108) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8634103152771341254720) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7453232278088559411208) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027071633) (lf 1116987274648551468) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1026913080728682536) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 8412724220483030745172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192107217) (lf 7305631306099873546252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404224882845061103626) (lf 1144000075715018776) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134152566751380) (lf 128654940913716) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882073) (lf 1103486371437723656) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3293511) (lf 6494019617145101828134) (lf 1597587)) (node (lf 55528357404707) (lf 1053965465221333016) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 6493920521460625080328) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653541) (lf 8634031075386093895708) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1117009263874179144) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7231979435594699227144) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 8855473075661373751336) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 9371999948313946046548) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7674737324360576057356) (lf 2007251) (lf 2007251))) (node (node (lf 2214830093) (lf 1116987273641295896) (lf 2214830093) (lf 2214830093)) (node (lf 1405189057927249944) (lf 8634103146174271488052) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 123159866687700) (lf 1103489670777962516) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293455) (lf 7969876227838769135638) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 7305703380186586021930) (lf 13221601413)) (node (lf 99517413531813) (lf 8412471988117571960860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 9060286488) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 9150638988642703196188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1117021358502264904) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 8781623031379431981064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 123154362794056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 131952938975276) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307530437) (lf 8855473106447699329120) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 7231844334202947633172) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829787) (lf 16107044888) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1843415) (lf 1103490771363348516) (lf 1843415) (lf 1843415)) (node (lf 3195173) (lf 7010501426313609642016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 7674737344151785357360) (lf 40134926082057)) (node (lf 56628003282983) (lf 128653330300956) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 9372062984415078187066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16711983273) (lf 7674566185375712411656) (lf 16711983273) (lf 16711983273))) (node (node (lf 3288473613) (lf 139647037456408) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 116559507521576) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 9150593979034708475980) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 6272568601973985820684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214797335) (lf 1053967666190827620) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 9150666049822886068324) (lf 135804250415303) (lf 135804250415303)) (node (lf 1999084) (lf 7969885233938512265236) (lf 1999084) (lf 1999084))) (node (node (lf 87045020344130017658339344) (lf 116553870278680) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1144019871287689374) (lf 16107044936) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8781505950983259668512) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 7969786163542802956324) (lf 1138821)) (node (lf 2886000675) (lf 1053958868151468056) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 123159664394326) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7231754255613330292744) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3391859) (lf 8781541999571487998020) (lf 1663115)) (node (lf 2751782921) (lf 1116978477548503068) (lf 2751782921) (lf 2751782921)) (node (lf 12175328511995280900106) (lf 1026932871938015304) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131407411962027) (lf 6494019600652427411464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 8412634124301227360296) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 7231889365801174908940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537361555) (lf 918826688060915736) (lf 10537361555) (lf 10537361555)) (node (lf 4362510361) (lf 864790089333997620) (lf 4362510361) (lf 4362510361)) (node (lf 66526426865737) (lf 1103496267042521096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7305703369191469744150) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3457353) (lf 7969786164642314584102) (lf 872488965)) (node (lf 55528894308389) (lf 1035953265466703896) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 136354743648356) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 7453151213295266594824) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 3441023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 8634040082585348653084) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1117010363385823304) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 7969849198544423469064) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 15301927012) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 7822230229749414133804) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916739) (lf 8412724221582542372950) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 1008905279020367896) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 12482838586) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007636) (lf 1103512760522489876) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227927) (lf 7969930271034297679894) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3490135) (lf 8781505956480817807402) (lf 1105927)) (node (lf 125906229469349) (lf 8412490002516081475612) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9371864826031473524794) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 8781325793804024987656) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 117656804573208) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1144050653250650184) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090855) (lf 6051198665889813790732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47830836371475) (lf 128652189450312) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 9150639026026098540640) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114800375) (lf 7305649324896429572116) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579287) (lf 954865381221548056) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 126456722931776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101255887) (lf 1103512761596231716) (lf 15101255887) (lf 15101255887)) (node (lf 3162407) (lf 7010528447911373914144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869319544422404) (lf 3359083) (lf 7305793463174249873470) (lf 79791760605869319544422404)) (node (lf 10847144907794660253702) (lf 864776895194464284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166964805) (lf 1116998268757803072) (lf 48933166964805) (lf 48933166964805)) (node (lf 131956832239784) (lf 6272631650169745866760) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 126455112319016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695943) (lf 9150611993433217990732) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017710) (lf 7674521151578461880332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893719) (lf 1144042957273284714) (lf 5972893719) (lf 5972893719)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 14430036119) (lf 9150639029324633423974) (lf 14430036119) (lf 14430036119)) (node (lf 210015244697662) (lf 7010483406417541988374) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 106113677910173) (lf 126450682888216) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 117661435084876) (lf 1581121) (lf 1581121)) (node (lf 15101272225) (lf 1103492972131467326) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 7674737335355692335136) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 6494001601647080685604) (lf 155653)) (node (lf 123708011454621) (lf 954875276826345496) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441187619047604256) (lf 131955086458956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483))) (node (node (lf 756683911430455428) (lf 3244399) (lf 7674737351848366751806) (lf 756683911430455428)) (node (lf 783718705347707014) (lf 8412580074508629049372) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933703852101) (lf 8265105220901695832128) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 7674584199774221926408) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 9372062994310682837068) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385))) (node (node (lf 2214797321) (lf 85766739034136) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 12080185396) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 9372063010803357253738) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114718399) (lf 6272631657866327261206) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1204359) (lf 3547567) (lf 8781505953182282924068) (lf 1204359)) (node (lf 11476983971) (lf 1026938369496236056) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 136353804124246) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 8781280757807751200776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8781560015069509140550) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 8633995046589074866204) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980291) (lf 1144026463994478664) (lf 13758980291) (lf 13758980291)) (node (lf 1062978719843958954) (lf 8781415865796572561416) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161191059) (lf 12885426187) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 8486466136592473571368) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 9371972926716181774420) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 7969786150348663422988) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6862900449933387776138) (lf 11543085080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362412057) (lf 7822338320538517733428) (lf 4362412057) (lf 4362412057)) (node (lf 66526963769369) (lf 1103492968776024076) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7453340372176197894166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 8781505954281794551846) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 1117024657037197336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 139653412798566) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 5903633718300100444168) (lf 15504007335) (lf 15504007335))) (node (node (lf 385035) (lf 85770966892568) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 8855446047466539712540) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1117015860944044104) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929871) (lf 7969876220142187741192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670533) (lf 16107233392) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491159056) (lf 11543314476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728707) (lf 9371981935014948159574) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 7969669061156398088212) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 13690830872) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 125356808634426) (lf 105015911276699) (lf 105015911276699)) (node (lf 14094516378) (lf 1103489671583268896) (lf 14094516378) (lf 14094516378)) (node (lf 3195163) (lf 7305631313796454940698) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3514795) (lf 7231979457584931782704) (lf 1122439)) (node (lf 8412526040113757855906) (lf 10469572636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 8412724206189379584058) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 7674539163777948139528) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433759) (lf 126452897726488) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 8412526037910170271784) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 8855392030659290234956) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777031044682629126) (lf 1008922873824018516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607889) (lf 9150503889449974857772) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 8634112179761805312100) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7231979442191768993812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564831) (lf 1008911876090232856) (lf 1564831) (lf 1564831)) (node (lf 140200686117051) (lf 13690830920) (lf 140200686117051) (lf 140200686117051)) (node (lf 2089175) (lf 1103490771497566246) (lf 2089175) (lf 2089175)) (node (lf 3326247) (lf 7969786161343779700768) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 8781397866791225835556) (lf 286731)) (node (lf 1008911880453079196) (lf 1053954470104891416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953567392) (lf 123159530176596) (lf 12953567392) (lf 12953567392)) (node (lf 15772459235) (lf 5682227753418909384712) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3375473) (lf 7969903271426765963326) (lf 106507)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039095364) (lf 9150593972437638709312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 1035920282600914984) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 9371810772940340330536) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 8634040113371674230868) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 6272613637970259607564) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84628054144109948558278664) (lf 1053928081825431576) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1387137825643986964) (lf 123157382692916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 1103473177297993736) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 7674593214670058078230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3211591) (lf 7674737337554715590692) (lf 1335435)) (node (lf 15235113123) (lf 1144031961552699416) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 128657893703776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789605) (lf 6051198663690790535176) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653543) (lf 8265096193911231774748) (lf 11879653543) (lf 11879653543)) (node (lf 129206509461699) (lf 1035944469373550664) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726093) (lf 7674638242969750470664) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 589835) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 9150593959243499175976) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360118928) (lf 9371981933915436531796) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1666396739890462770) (lf 8781505939988143390732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15944730714125) (lf 1026915279751708696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405158271601672216) (lf 8634031088580233429044) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 136904298930391) (lf 1103473178103300116) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 7674737338654227218470) (lf 13221568645)) (node (lf 125905424130211) (lf 92369446043676) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276964839618) (lf 136355548954736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 6493929528659879837704) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723245044590002182) (lf 98965106622488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 8634103132980131954716) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 1080990361923141704) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 7674755336560062316552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848892909928580) (lf 112159514787912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783081) (lf 125355869110316) (lf 106114751783081) (lf 106114751783081)) (node (lf 5973385237) (lf 9150612004428334268512) (lf 5973385237) (lf 5973385237)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 15301640216) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 139650460008506) (lf 104466155389082) (lf 104466155389082)) (node (lf 696397) (lf 1103512761327796256) (lf 696397) (lf 696397)) (node (lf 3178785) (lf 8781505947684724785178) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3457381) (lf 7305793455477668479024) (lf 1122313)) (node (lf 8412526040113757855876) (lf 123155772080156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 9150611983537613340730) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999657) (lf 7010483398720960593928) (lf 16711999657) (lf 16711999657))) (node (node (lf 1187857) (lf 131950724382744) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 105564391079976) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8486511192379956658252) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 7969660049559096819724) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117658348609670) (lf 1144031962157006934) (lf 117658348609670) (lf 117658348609670)) (node (lf 8855301943827497320592) (lf 8855392013067104190508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564384967) (lf 8855491123045232099428) (lf 14564384967) (lf 14564384967)) (node (lf 16712130777) (lf 7674728321559367811092) (lf 16712130777) (lf 16712130777))) (node (node (lf 53328528777241) (lf 1116998268757737496) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 15301640264) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114521807) (lf 1103492970789290026) (lf 17114521807) (lf 17114521807)) (node (lf 3309867) (lf 7453340377673756033056) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 7231916400593078714404) (lf 548899)) (node (lf 1335331) (lf 963886874261880856) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 131955623329876) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3482023) (lf 8781623061066245931070) (lf 1155211)) (node (lf 22542605918217) (lf 1008892084880998428) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 8634112159970596012096) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307900334283) (lf 7674593206973476683784) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 7822338313941447966760) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 8486511196778003169364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107185) (lf 7674566187574735667212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 11274616856) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098977826827436180) (lf 131953475846196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 1103489669972656136) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 7010528442413815775254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7231916401692590342182) (lf 1597603)) (node (lf 55528894275619) (lf 1080987063388209176) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 7010429355525432049672) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11342749833) (lf 8855392004271011168284) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921925) (lf 1144030862041055304) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 7305766411889671651336) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 14362402902) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 8855491090059883266088) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 9150666041026793046100) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7969885229540465754124) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 12080021528) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058732556312) (lf 9150611980239078457396) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 1117015867454570708) (lf 1103490770289606676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 7674737329858134196246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 7969786166841337839658) (lf 11074183301)) (node (lf 95119098552453) (lf 6641602571436743295004) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 1144016568389795898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 9328721944) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 9371999917527620468764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 1144042956669141064) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110621361578709332567638062) (lf 5534689831825006821388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519248516) (lf 123154631229512) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318390276241) (lf 136350985551916) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307530389) (lf 9150621011627589025888) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 7305631310497920057364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829783) (lf 16643981336) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244511) (lf 117660629778496) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843407) (lf 1103492970386636836) (lf 1843407) (lf 1843407)) (node (lf 3227941) (lf 7231862355198526914592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 7969885249331675054128) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 131951865233436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575865442438) (lf 954868679756546112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081577) (lf 7969714090555602108424) (lf 16712081577) (lf 16712081577))) (node (node (lf 5435957261) (lf 139647305891864) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 117659019165736) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 9371954907919625748556) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 6493929530858903093260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48930482233367) (lf 1080989263955099748) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 8634085127377715462188) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 9372026978707803340900) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087))) (node (node (lf 87046200935750735069642768) (lf 117653516124184) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588751483038) (lf 16643981384) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332287299617) (lf 1103512762401538096) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 7305793446681575456800) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 7231979450987862016036) (lf 1204357)) (node (lf 11208532131) (lf 1080980466318344216) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 125358687682646) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7305541231908302716936) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3539315) (lf 7969903274725300846660) (lf 1155085)) (node (lf 3288670245) (lf 7822338307344378200092) (lf 3288670245) (lf 3288670245)) (node (lf 12175328513094792527882) (lf 1035940071326974024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 7010528434717234380808) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8486421100596199784488) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 9371954912317672259668) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177937) (lf 7453250294686092181516) (lf 16175177937) (lf 16175177937))) (node (node (lf 12550643867) (lf 954855485616750616) (lf 12550643867) (lf 12550643867)) (node (lf 8120705077) (lf 8633941016587685855284) (lf 8120705077) (lf 8120705077)) (node (lf 48933972287513) (lf 1103512759717183496) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 8781442903887011250214) (lf 1409359877)) (node (lf 55528894341157) (lf 1117018059967332376) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 139653278580836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 7674512142180183867400) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 9150548916650155622428) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448837) (lf 1144031961552699464) (lf 5436448837) (lf 5436448837)) (node (lf 8855504637150434525356) (lf 8781505937789120135176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 15435874311) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 8264952087519248678956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 6124994653782087483412) (lf 1859795) (lf 1859795))) (node (node (lf 87971467575444) (lf 1026919677798285336) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414164371814629418) (lf 112162668904506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1728715) (lf 1103472079396962336) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 8781587010278994346006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3318163) (lf 7305793452179133595690) (lf 73735)) (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 8265096210403906191418) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8264916056523206393896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027648652) (lf 8265096220299510841420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203907735787) (lf 6124985642184786214924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256524826167014998022) (lf 131950455947336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 8265006130714777223212) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109332) (lf 9371999954911015813216) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 7969732111551181389844) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095707) (lf 1116994970222805016) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719620923834398) (lf 128655746220096) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114603735) (lf 1103475378334548006) (lf 17114603735) (lf 17114603735)) (node (lf 3211559) (lf 7231889376796291186720) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014209030) (lf 3391851) (lf 7453367415764194721854) (lf 79791760605869320014209030)) (node (lf 10847144907794593103878) (lf 7527136358968959959068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 7822338327135587500096) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354878750888) (lf 6493992579054663139336) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 3288604689) (lf 85770967253020) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 128654135607336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 9371972922318135263308) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 7969669056758351577100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 9150611975841031946284) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 9150666050922397696102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244632126) (lf 7231844335302459260950) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 123705863954589) (lf 128649974579224) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592305) (lf 123158993305676) (lf 4362592305) (lf 4362592305)) (node (lf 15101206689) (lf 1103492972534120516) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7969885240535582031904) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 7453232293481722200100) (lf 286725)) (node (lf 123708011454609) (lf 963882476215304216) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 136353133035596) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 1103500669920936016) (lf 7181475939) (lf 7181475939))) (node (node (lf 92368171745412) (lf 3285391) (lf 7969885257028256448574) (lf 92368171745412)) (node (lf 8486285992611741450374) (lf 8486367050803601473564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 8412724209487914467392) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 7969732104954111623176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 11275427880) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 864783492264230952) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 7674539165976971395084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48930482233353) (lf 963856087935844376) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187621) (lf 112162266251316) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 9372063014101892137072) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271870) (lf 6493992586751244533782) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335431) (lf 3178821) (lf 7305793448880598712356) (lf 1335431)) (node (lf 12013854883) (lf 1035945568885194776) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 139652339056726) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 5534689829625983565832) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112709673787525) (lf 3449251) (lf 7969930297422576746566) (lf 112709673787525)) (node (lf 92919941079177) (lf 8855355975473992138780) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243971) (lf 963886874261880904) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 7231916385199915925512) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403111059) (lf 12886040640) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 8412724196293774934056) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 8634112170965712289876) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 7231979437793722482700) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 864785690750451736) (lf 1286173) (lf 1286173)) (node (lf 8120705065) (lf 8855355988668131672116) (lf 8120705065) (lf 8120705065)) (node (lf 66526426767385) (lf 1103512759985618956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 7674701301061115166742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1144050653250650136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 131957099724906) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 6051207670890045292552) (lf 16577847527) (lf 16577847527))) (node (node (lf 385055) (lf 85771235328024) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 9150593952646429409308) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871749) (lf 1144037459110920264) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 7674737322161552801800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117110136348821) (lf 16644104312) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 116559775957036) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728659) (lf 8486529217773582450784) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 8781325800401094754324) (lf 2007269) (lf 2007269))) (node (node (lf 2214846491) (lf 14227767320) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (node (lf 794709) (lf 1103490771094913056) (lf 794709) (lf 794709)) (node (lf 3244315) (lf 7674566195271317061658) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3375461) (lf 7305766433879904206896) (lf 1237127)) (node (lf 8412490009117514285188) (lf 112160655638556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 8855446063959214129210) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504023721) (lf 7969687068957837836296) (lf 15504023721) (lf 15504023721))) (node (node (lf 1695903) (lf 126453166161944) (lf 1695903) (lf 1695903)) (node (lf 1351104630041640972) (lf 9150395800859894513704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 7305577262904345001996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86871553228934) (lf 1117009264881107028) (lf 86871553228934) (lf 86871553228934)) (node (lf 7084346957107568115856) (lf 9371864818334892130348) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104419557713788998) (lf 8855473108646722584676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1144050661371723990) (lf 7305766418486741418004) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1318945) (lf 1026926274868150296) (lf 1318945) (lf 1318945)) (node (lf 140200686117039) (lf 14227767368) (lf 140200686117039) (lf 140200686117039)) (node (lf 1761439) (lf 1103492970520854566) (lf 1761439) (lf 1761439)) (node (lf 3162411) (lf 8781442900588476366880) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 7674611236765148987428) (lf 548875)) (node (lf 8265006124671624773776) (lf 1080976068271767576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115624206496) (lf 125358553464916) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789635) (lf 5903588682303826657288) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3408241) (lf 8781560010671462629438) (lf 221195)) (node (lf 1384489) (lf 9371810766343270563868) (lf 1384489) (lf 1384489)) (node (lf 12101460469257547055112) (lf 9371954901322555981888) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407546245347) (lf 7231871349203642138632) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940553) (lf 1053934681110429736) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 918826688061177896) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 9150548947436481200212) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 7010483400919983849484) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1269787) (lf 1080949679992307736) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 125356405981236) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1103475376321282056) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3227975) (lf 7969885242734605287460) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6124985639985762959368) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 11342766217) (lf 8412670146501176623132) (lf 11342766217) (lf 11342766217)) (node (lf 15772246211) (lf 1053958868151468104) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 7969786148149640167432) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 9150611973642008690728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 8855491114249139077204) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 7674728317161321299980) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 1035922479140667416) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732654632) (lf 8855392017465150701620) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136904298930389) (lf 1103478675661520916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 7969885243834116915238) (lf 10000375941)) (node (lf 99517413499043) (lf 7527028272577902870556) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 139654083887216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 7010438362724686807048) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 1105944) (lf 1187979) (lf 1187979)) (node (lf 102816082649251) (lf 8634112140179386712092) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 1144040757645852744) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 7969903241739952013320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248530) (lf 116557292929096) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030849705) (lf 126455380754476) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704818709) (lf 9371972933313251541088) (lf 5704818709) (lf 5704818709)) (node (lf 8523817079) (lf 7674539170375017906196) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112411) (lf 15435874328) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 12885491776) (lf 102816283967642) (lf 102816283967642)) (node (lf 696349) (lf 1103473179177041956) (lf 696349) (lf 696349)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321)))) (node (node (node (lf 22541666164741) (lf 3506533) (lf 7674728336952530599984) (lf 22541666164741)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 9150620990736868098106) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081637) (lf 7231844327605877866504) (lf 16712081637) (lf 16712081637))) (node (node (lf 1140957193) (lf 136348502523928) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 11274879016) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 8634085144969901506636) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 8781316788803793485836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1677910037) (lf 1117015861950873696) (lf 1677910037) (lf 1677910037)) (node (lf 8855301943827497287824) (lf 9150539918246993887276) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16577667287) (lf 9150639028225121796196) (lf 16577667287) (lf 16577667287)) (node (lf 136905708437720) (lf 7969876226739257507860) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 53330676293661) (lf 1144019866924613656) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 15435874376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17114521759) (lf 1103489672657010736) (lf 17114521759) (lf 17114521759)) (node (lf 3326251) (lf 7674701306558673305632) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1008922871206674456) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 136353669906516) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3506545) (lf 7674737355146901635140) (lf 1269899)) (node (lf 3288670247) (lf 1035913683047874588) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 954875276826345544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900334251) (lf 7969741112153366380552) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7674638256168252833928) (lf 12080734260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 7896125290236420390952) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 8634085149367948017748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194321) (lf 7674584201973245181964) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 837761893560287256) (lf 102815008792731) (lf 102815008792731)) (node (lf 134152566636692) (lf 136351522422836) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769429) (lf 1103490769484300296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7969759134248457289750) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7453277330577507614758) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1117015860944044056) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 128658162139236) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879653513) (lf 9150539909450900865052) (lf 11879653513) (lf 11879653513)) (node (lf 5436448843) (lf 1008923970718318664) (lf 5436448843) (lf 5436448843)) (node (lf 15906676941) (lf 7453340364479616499720) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 9372026945722454507560) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 9372026969911710318676) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397517) (lf 98960878764056) (lf 88521223397517) (lf 88521223397517)) (node (lf 11511308769137906745368) (lf 8855473082258443518004) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 136354006221012) (lf 1103492969312894996) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 7231979454286396899370) (lf 13221666949)) (node (lf 125905692598437) (lf 94568469331996) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839556) (lf 7822338323837052616762) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 112159246352408) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 94569274638376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 1117024657037197384) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332299202606) (lf 5682263784414951669772) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47830433718291) (lf 125353386082376) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 139649520484396) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112149942421) (lf 9371981940512506298464) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 7674566191972782178324) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819112095) (lf 17046683672) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956091) (lf 123158187999296) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089185) (lf 1103496268921569316) (lf 2089185) (lf 2089185)) (node (lf 3260709) (lf 7969741125347505913888) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 8781541988576371720240) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 963875879145504832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855972) (lf 8781370829800298774536) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2214731785) (lf 810733703893778460) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 123156577386536) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 8486529206778466173004) (lf 1695947) (lf 1695947)) (node (lf 140203773452463) (lf 7231799293808627335180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 1053968765702455398) (lf 1677910025) (lf 1677910025)) (node (lf 3557187619) (lf 8855446056262632734764) (lf 3557187619) (lf 3557187619)) (node (lf 14430134471) (lf 9372063007504822370404) (lf 14430134471) (lf 14430134471)) (node (lf 210015244697710) (lf 7969930269934786052116) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 87046201075363972919787536) (lf 123151745351704) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1144019871287591070) (lf 17046683720) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401054597152) (lf 1103489673596534846) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 7674728328156437577760) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7305766427282834440228) (lf 1335429)) (node (lf 11476967587) (lf 1117009263874179096) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 126458199326806) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3252619) (lf 7969930296323065118788) (lf 42334217805837)) (node (lf 26940786647049) (lf 8265060165114212745244) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 1053954470104891464) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458690250) (lf 7231889363602151653384) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 8855355982071061905448) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 8634103163766457532500) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 7674611223571009454092) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579283) (lf 1008898681950502936) (lf 10671579283) (lf 10671579283)) (node (lf 3557105689) (lf 954862082686779444) (lf 3557105689) (lf 3557105689)) (node (lf 66526426865689) (lf 1103463281961631756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 7231979452087373643814) (lf 2483101701)) (node (lf 55528357404677) (lf 1144039658134208536) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289283) (lf 128658296356966) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 7969660047360073564168) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 8412724189696705167388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1026943867054456904) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191848) (lf 9150395803058917769260) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761491) (lf 8486529212276024311894) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 7010438369321756573716) (lf 1859763) (lf 1859763))) (node (node (lf 87971467575436) (lf 12482723864) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814629402) (lf 116560715481146) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1728667) (lf 1103473178908606496) (lf 1728667) (lf 1728667)) (node (lf 3293463) (lf 8781623039076013375510) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3408225) (lf 7674728333653995716650) (lf 188423)) (node (lf 125906229502117) (lf 8412526031313100505116) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 6125012661583527231496) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 123154631229464) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 9150359772062875484200) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 6272559594774731063308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517438318590189256710) (lf 136348502523976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751733905) (lf 8633941012189639344172) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098995421161226388) (lf 9150666047623862812768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 7231916391796985692180) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302683) (lf 105557948629016) (lf 1302683) (lf 1302683)) (node (lf 11732696719070832476190) (lf 131954281152576) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101255839) (lf 1103478676869480486) (lf 15101255839) (lf 15101255839)) (node (lf 3227943) (lf 7010555469509138186272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454789) (lf 3441003) (lf 7674728344649111994430) (lf 92918464454789)) (node (lf 96218610196643) (lf 7822284264148849655836) (lf 96218610196643) (lf 96218610196643)) (node (lf 48933703852103) (lf 8265060184905422045248) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549855912) (lf 7010501413119470108680) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 131952670539816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1958095) (lf 9150639015030982262860) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 7010456379322219577356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797333) (lf 1144046255808168048) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 8634112148975479734316) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 9372026979807314968678) (lf 1777753) (lf 1777753)) (node (lf 17114783983) (lf 7305631311597431685142) (lf 17114783983) (lf 17114783983))) (node (node (lf 123708011454623) (lf 131948912115736) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592289) (lf 125358016593996) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 1103512763743715396) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 8781541979780278698016) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 7674593222366639472676) (lf 548869)) (node (lf 864779649745649808) (lf 1008918473160097816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624206496) (lf 139651667968076) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323))) (node (node (lf 92368641532038) (lf 3309935) (lf 8781541996272953114686) (lf 92368641532038)) (node (lf 1035920284480454790) (lf 8633941003393546321948) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933166948361) (lf 8486511185782886891584) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 8781388844198808289288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 92368305455144) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 7822284270745919422504) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723713616) (lf 6051252709085342334988) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5972959257) (lf 1026906483658555416) (lf 5972959257) (lf 5972959257)) (node (lf 3557187605) (lf 116560312827956) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348809) (lf 1103469878763061256) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3227973) (lf 7674728330355460833316) (lf 1597575)) (node (lf 15235080355) (lf 1053959967663112216) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 125359358771296) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 5682263782215928414216) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 95118293082253) (lf 3473785) (lf 8781623065464292442182) (lf 95118293082253)) (node (lf 11342766245) (lf 9150503880653881835548) (lf 11342766245) (lf 11342766245)) (node (lf 15772262603) (lf 1008922871206674504) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 7305703361494888349704) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 589831) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8634085125178692206632) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 8855473099850629562452) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 94562832187416) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705049) (lf 9150503893848021368884) (lf 8120705049) (lf 8120705049)) (node (lf 123709622509781) (lf 1103469879568367636) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 7674728331454972461094) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 6346436651858344083484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311429) (lf 136355146301546) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 6124994647185017716744) (lf 16040911047) (lf 16040911047))) (node (node (lf 647199) (lf 92368036757528) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 9371954881531346681884) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1080989262411497544) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 7969885227341442498568) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283269) (lf 16644137080) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783085) (lf 117659287601196) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8634103170363527299168) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7010456383720266088468) (lf 2007253) (lf 2007253))) (node (node (lf 2214846487) (lf 14362001432) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 131953878499386) (lf 104466155454634) (lf 104466155454634)) (node (lf 794701) (lf 1103492970118201376) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 7231979445490303877146) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7969849220534656024624) (lf 1368199)) (node (lf 8412526037914533249156) (lf 116558702215196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9150593969139103825978) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712081639) (lf 6051252706886319079432) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695919) (lf 128651921014808) (lf 1695919) (lf 1695919)) (node (lf 1351106279510409228) (lf 9371756729744811786280) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 9371900864724097204300) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 7453151215494289850380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 1008923973335646294) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827497320616) (lf 8265096202707324796972) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14564384979) (lf 9150621013826612281444) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 8781505944386189901844) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 1053947873035026456) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117023) (lf 14362001480) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089167) (lf 1103478677137915946) (lf 2089167) (lf 2089167)) (node (lf 3195179) (lf 7231979448788838760480) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7969759141945038684196) (lf 286739)) (node (lf 1008911880453079184) (lf 1117004865827602456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953452704) (lf 126458065109076) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 6051162634893771505672) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3441009) (lf 7969930293024530235454) (lf 352267)) (node (lf 26940786663461) (lf 918820090991411228) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039078920) (lf 8486529200181396406336) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407546245323) (lf 7305658325498614562824) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 954855485617012776) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 9371909876321398472788) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194349) (lf 7231844329804901122060) (lf 16175194349) (lf 16175194349))) (node (node (lf 85231410240267290920763402) (lf 1116978477548142616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152566751396) (lf 126455917625396) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106505241) (lf 1103478674856214536) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8781397859094644441110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3260743) (lf 7969930278730879074340) (lf 1335443)) (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 55530236715075) (lf 136354475212896) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676901) (lf 6272559592575707807752) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318121808009) (lf 8486457122796149047324) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 1080980466318344264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177957) (lf 8781442887394336833544) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8634112146776456478760) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 9150639019429028773972) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007267) (lf 7969876222341210996748) (lf 2007267) (lf 2007267))) (node (node (lf 2214830101) (lf 1080958476085461016) (lf 2214830101) (lf 2214830101)) (node (lf 1405189058732654616) (lf 9371900851529957670964) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1117015867454570708) (lf 1103486372243030036) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 7969930279830390702118) (lf 11074117765)) (node (lf 125906229436579) (lf 8264898035527627112476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 139654620758136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 7231799291609604079624) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187975) (lf 1138712) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 9371981903129110954012) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 1080992560946430024) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 7969930263337716285448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 117656804573256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607919) (lf 128654404042796) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544182333624451366932) (lf 8634112177562782056544) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 15704342552) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 112163071557696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 630813) (lf 1103478676735262756) (lf 630813) (lf 630813)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 7969876242132420296752) (lf 40133852209157)) (node (lf 56627600613411) (lf 126454307012636) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 9150639005135377612858) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175112361) (lf 7305631303900850290696) (lf 16175112361) (lf 16175112361))) (node (node (lf 2214731789) (lf 136348770959384) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 112161460944936) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712335) (lf 8855446073854818779212) (lf 1712335) (lf 1712335)) (node (lf 140203773485263) (lf 6051207673089068548108) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619768329) (lf 1035953267681312868) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827363070096) (lf 8412724198492798189612) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14564384919) (lf 9371999957110039068772) (lf 14564384919) (lf 14564384919)) (node (lf 2007277) (lf 7674737328758622568468) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293657) (lf 112155286896664) (lf 53330676293657) (lf 53330676293657)) (node (lf 1144019871287689390) (lf 15704342600) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465017401502) (lf 1103490772168654896) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3375405) (lf 7969849211738563002400) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3162431) (lf 7674638258362913259556) (lf 1106053)) (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 139652204838996) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7010393326728413020168) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3359091) (lf 7969885260326791331908) (lf 1400971)) (node (lf 26940786663433) (lf 1053928081825792028) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094859710474) (lf 1008918473160097864) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411962059) (lf 8781397851398063046664) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 98965106786356) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8265060171711282511912) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 8855446078252865290324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 7969732107153134878732) (lf 16175194289) (lf 16175194289))) (node (node (lf 102814874558611) (lf 92363808899096) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362510377) (lf 139650057355316) (lf 4362510377) (lf 4362510377)) (node (lf 53332287332377) (lf 1103492968507588616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 7010555464011580047382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3424585) (lf 7674638259462424887334) (lf 1089541)) (node (lf 55528357437477) (lf 1144037459110920216) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530236715013) (lf 131956697071716) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792726454291169416) (lf 9371900838335818137628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 1053959967663112264) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 7674701293364533772296) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 15033524320) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 98967589650476) (lf 62125695672337) (lf 62125695672337)) (node (lf 1745107) (lf 9372062998708729348180) (lf 1745107) (lf 1745107)) (node (lf 2023635) (lf 8781623033578455236620) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 954862082686615576) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 9372062981116543303732) (lf 1531963) (lf 1531963)) (node (lf 136354476007638) (lf 1103496267847827476) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211543) (lf 7674755344256643710998) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 7969849217236121141290) (lf 13221798021)) (node (lf 99517145063557) (lf 7822194192156302082076) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 7969669054559328321544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 116557292929048) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 774711499716657192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062963875027697804) (lf 1144046255204073544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110621361574202983892762670) (lf 5903624713299868942348) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47830836387863) (lf 126452897726536) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 864785691287486508) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 8855491120846208843872) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7231862348601457147924) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319071) (lf 102259413696536) (lf 1319071) (lf 1319071)) (node (lf 69823350956063) (lf 125357211287616) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843359) (lf 1103500666968145956) (lf 1843359) (lf 1843359)) (node (lf 3309861) (lf 6494019613846566944800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 7969930285327948841008) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 139648446742556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453701) (lf 1080969471201968192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122792) (lf 6125057697579801018376) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 125355600674856) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 8855464088253328293964) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017742) (lf 7453160222693544607756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 48929945346057) (lf 1144040758250029158) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 16577650887) (lf 8855491124144743727206) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563640382) (lf 6051252714582900473878) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87046201075363972785569808) (lf 125351037042712) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1144019321196232862) (lf 116561923440716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101272273) (lf 1103490773108179006) (lf 15101272273) (lf 15101272273)) (node (lf 3178801) (lf 8781532972581023940640) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 7674701308757696561188) (lf 1597573)) (node (lf 12013838499) (lf 1144030862041055256) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 128657222615126) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 7674476113383164837896) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 8781587035567761784900) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 8412634117704157593628) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 1080976068271767624) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469458690218) (lf 7674611221371986198536) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10403094675) (lf 12885426183) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 7896161319033439420456) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353741) (lf 8855464092651374805076) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7969759128750899150860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 1026913080728420376) (lf 12550660251) (lf 12550660251)) (node (lf 8120606761) (lf 1008905279020531764) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769417) (lf 1103473177566429196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 7231979443291280621590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 7305766428382346068006) (lf 4630585349)) (node (lf 55528894275589) (lf 1117019159478976536) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 8781316786604770230280) (lf 16040911075) (lf 16040911075))) (node (node (lf 385041) (lf 1105931) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8486511165991677591580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1053965465221333064) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 7453367386077380771848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283283) (lf 15435874315) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 102266124582956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 8634112172065223917654) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7305586274501646270484) (lf 1728691) (lf 1728691))) (node (node (lf 86321998758028) (lf 12885426200) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414162721943142426) (lf 117660227125306) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1663131) (lf 1103475377931894816) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3473761) (lf 7674737340853250474026) (lf 319495)) (node (lf 125906229436549) (lf 102265050841116) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 8855392020763685584954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 6272586614173472079880) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 125353386082328) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 98967321215016) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8486457149184428113996) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 6493920523659648335884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777027746147745798) (lf 139647037456456) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132504104607913) (lf 9150449846254446313516) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098997070629994644) (lf 9372026976508780085344) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095703) (lf 954868679756480536) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 136352327729216) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114603727) (lf 1103486373450989606) (lf 17114603727) (lf 17114603727)) (node (lf 3260711) (lf 7453277327278972731424) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756683911430455428) (lf 3457387) (lf 7969876249829001691198) (lf 756683911430455428)) (node (lf 127004935774371) (lf 7896071240443822080028) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120453641) (lf 7896161332227578953792) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549839528) (lf 7231862342004387381256) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 136350717116456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 9371999943915899535436) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 7231817308207136849932) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677893641) (lf 756690501989793816) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 9372063008604333998182) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388927) (lf 7674566193072293806102) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 106113677893777) (lf 136347495497752) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 126457528238156) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709555343520) (lf 1103492972668338246) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309873) (lf 7969930276531855818784) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p39595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a912c11309da03a2911c113243b13bc0744083856a020a044c04b056a0222040c0e9003202023d4c05b0196016c3d488ad0f2a487403952218e0a144a90fc5f90af548761468282a43720a43ca521980b602443c79204a207016c88151d980ce476290bc639113221ca8eed1dd03e947f620b91fca30f461c0655215861a4572909c82b107f22bc41f5211812e0c64074520f8532462602d80cb0f5222b43ca8077000a47e21adc35b01d12cd608782089667032c8c4815c96632cc459986cb16694836033831b01d1482e2f88516a4131afc6695103852e0d0c881915ca40b137c02d84172409481e02d920588fe117a3d6c7ad0195480e4238512a2c7458c06552018a4603a23d6c7ad0f3201da3d9c7b3019547fe02d816f02b947f6341849aa3f71ea406551f984d609d28fbc1750fc147d68818342913322c444c872aa3e70f5457451f180b60a4c01e8072a3df0ee41ec51ed8f321fea8f5c16f01ea0a5c18387e0a2d70ffc1a147e180b6465c42d87e104e6003c002916aa32f016c3ce87bd232d461e8c38278a3d31c841b451e7a3161f128b8c015019645c43c447eb90b61faa8f2c06503c215bc0b34827913a209a419c81d10651eae3d580ca83e346e40f851e38f321e928f0c11b02b50af61dc82bca203019c88051df811e0af2408c8b1102147768c587cca3b7018c023810b01051e9e3f5885b0f4d47663278472a34f024c08282f1234d1e363c6884ca29b0c6c141407f81a2037403f510186364532451c8a511451ec63d880ca8fcb1f94880833aa3af30442e28c2aa3ab147c39151d38eaa1de28e8c1db07ed473e1d089cea39b273c1d08b90a397455420751c9808a0404875515582064552459c8b5116644fa8e3c0490109471627880e8a387011c0424acf82022b3a8e0c0cb22e21f9a8dfc8ad0fc9441e0249106a37b086431b827aa37722743ee51b98f9a1e6644e8798a36f05bc0f851b580ba032c8c48162a3671fdc1a1480f916a203a8d8c1110bfa083a8d7c0e507ed46b63f39191067d1e8e45787a2a357456c19f51a9a17a21928b2c72b22ca21928d3c04f0165466e047805f0432466c15f87db234b22bc3f35187a30e1f728d1c203081d468602f919aa30303c4170833e959f024c02280b28fb31b04567478f90661e36065878f0f651e1e3ec87e10f0e1e343ca88312301467e3d680caa303460403b482d913a20b28cec7e110b620c28cdc21904e946660ba91588f73011c876478b80ba03dc150817501961ea43d687870f161e543dc919780e6000c0ad50e1809243828c1d1830195465604f833b23271e8c8c8c8af0ff101fe023807ea31f011c0848088a31b026427580e8a30b4614065518b913a1ee28c4c7b9230f22743d651858f5e43f40ad51838f620d043ffc78d0ffd4606003845ea2ab024c0dc91548f6b22b43da517f80ba00f407a816f22b301cc06591590f291f1e44287c6a2fb0fdc0ea840ea2cf459c3ec517b8396056a8bcc401067545de45687d8a2eb018c03f47c3915e1f0a8b9c103081d20a64568828a2e322bc3d5516f8f9607ca8b1d1630f6145b608e81648f771eec44287dea2d7056c03991698f6a459e4568794a2cb22d444b516384e645863c687e0a2bf22dc43dc8b110f509ae3f080cb0f1a1ec2131c263003a09aa8aec21904e5456e06587f722b322b43d451578562103a8aac04d0165454e068915181a60fda8a7c067064e453610d8282a22344443bb408580c60212448c8bb0e121e463c88890a2971d343bb90bfa17e1da2869c04b21a5452627f84d287e309641c743ef87e2038c1f746e18dc21e123b6c7470b521db2113c225044e1d028a3c7470ee14516286870ca28702a426d51418e9e1da289fc74d0ef120064588800a27b1d5c22c8564a277039c2f75139844200d289bc7430a6a16a40a2855aa26b1d0c3b651338a461c8a898c7590f091f062ef91248f271e4c3e0512f80a60992896c2030bfd215645a8854a2570f241e5837d05a544a68918740900722944015127881a44961b1834f01d1448e01780310c35448605482010379447e0ff80a9037944763978770a2370c8c168511986420b4a88bc6b50886134a88ac6ab094e134a889c77522231c1c297c8b3116a222a293c52701aa14ba887c01b0062113210fc21f043a0f32886c3c9079a442e04b821d06460b4a884c5790aea04ba883c063056602121c7c749071d44160a4802f04cd440e3ec9101915a1fda40bc8ad102d43fe06a80e5041143f644287baa1f711bc87cc6410c961d0287bc377071d43d606d80e10069088610f82210e8143ce03484f308d943c627e80e8a1df137c28a50ed821243ae0318080842304740a5420b8422034410550e98e861d643b650e78bf64396277852ca1c719fc33c875b0ed90abe031810b055e020a870c0630566020a86fc10f06d543763ac875f0ce9436e18f86fea1b313b486bc069083211ba86ac4ed0a59434e031810d01054346031810d0101433e276846ca19b14fc2a0873f0e620e3c865c25f049e00d2864c7310ee1431e11182d0a18b2284433c8b110cd430e39890c18d721dc285fc89f217b22d445950bb8a7214ec01a50b9866a1c3285bc22306420a2a85ac5870a0e42aa859d0b117ce167c60c50b18b1216345f450af866a0b8a856c5090a1a33c2855c4590915) (ReplayFast.packedGroup 6 0x11ec240906ea61f0c7c38c84f10df54c3635c84d8a6171d843c251e9856247a2984c12b06ee068a044c10b01114c1e0e7815aa60b18c42275303823e07440d981a2a603098c132837907211e9e18682190f4d492e354924aa35b0b6c10b91aca5ff0da4073852aa5fb023402f8313039a458a927c72d0ee1195e30c924e8ca3194432b8740a5f7186c3a052f9a2aa06e402682f505e2451c95f52f7884a108c3a052f5906611728e0c08f061e0ee48e052f3821622d2978c29924294bbe276846ea5db14d42ac52eb842a47c4974d16704e54b9e27d846ea5cb1c743b852e38bf6083a970c039090a12f403a91e301414b7e0f08164a5bb1aac35152db8e061b4296cc01922e94b5e36d86a0a5ab00648755277861a0864047805f0f621fac93b52d3863e1c5c1b452d1851a45d2914c06524514b3e30186248e3f1c7c3b852cd85e61dc2965c5fb04194b260f183eca58f0ee40e6818ea58b0f8407452c3863a078c91152c1a56e02da953c1e3254d4afe0a5815302420e3a95ec6ff0dfa184435152bb8dba03a295cc56102cd4ade3588770a56b1ab417f52b3903a1f8a958c11d02cd4abe0b3803108d94ab69038450a48b4914955c01b21d54a6e27e929aa553106423652a7865643c2951c4f925454a9635386a2a54715e423952a1a37207ca94fc4f908d949b69369214a53b20343ef529b8f0649fa92fc2df24bd4a661b983baa52f1c0c33c529588a21ad426b52938af211b2948c4ed0a514a3e38d8770a51b1064945c56b08d94a26019844ea507218c3d9879510664a0a943c48900f54a161108264a50701dc003845ca5031d0c3b8516f90c645ba901c863240549fe19586fea4fb00bc134527b8276092401a5279883211d293bc2c1076e0fb293ac22104d149ce3cc8076a4e3104c22f526f83be45b2936c7df101a0eaa8d6c305235a0afa935c78306560fd2934c02f024e0e441345267a42a1eec8bd52658c621142931c7b522f549861db83f907d945ae20c84508fcb0b74182808f22d600143f2525f8082085c3d3c09f0f4e0afa92ec08f05b6085c3f25247809245d2912c17f00e5486608192490169481e20f841d0e8147fe02782f709a202da8fec07322d245ea8fdc2f70ee147e60888528a3d718bc3b851bda37648528cdc16f22f546560269246a30f09e48bfd19d08bd1ea603387a88fcb0c143f2516b81164652882c05f23f1440e02f9186a1f701a487d48b5808e43aa458c4e5243122be18391028f0f01843c348ad838e45fa15ec08f05792296184916a913b02448fe489b80c246f244bc0532209020e0348082912701a49124889838e47fa443c1c723d52216270920691030c348cd407780b601da039c05b00e501e602d807880eb016c03a407b80b601ea0c7c08d031d09ce02f82728147022c05142bf811e0afa0c8c08d0321117e030845e813f022c04f44958122125222ec06108b9118e030846288c30184230427780be09da13ac05f04e909e602f827882c701740b1415d80ba05720afc05d02bd058602e816082b701740ad44938122124a24bc091092d126604884988143022c05042c1811e0b0224dc091093521d6452887490af229442b4837914a20da434c8a510d11fc645887f09017227440547d3913a1f4a431c8ad23f520f64568880904722b441e482190462082403c823100d1fd641187f490c3218c430485990c62162429c86310a520ee431883a90ff224c43f4877912621da41cc893107121ae449886a8f1322d43c44879916a21e2438c8b510e1207640e8888909b2074426485b90b6221a3ebc85b0fad2036442880c8f9f22143e74015915e00523e8c8af0fa11cae44d872a8f13225c39540158f1200520f8c0f500b607c292dc3b9039a0c3c1ec525986461b6c1f182d6a42b017c90a517b823601748bd5257820201148ba51d989da47628a6c06722991db63ae876ca233025c88c511b812e446a867c069219d435608690d4a1cf044487340bb812602ea05bc093016d0e4e3a483928507019c14144af813212ba145c06705150a1e0338286850b019c142428980ce0a2216bc09705ad0b4604b82d085a7025c16950c7812e431a16ac09705a9156e3a3855a88df01a4237416580ca05920b5c06502d5021e0318086816b024c05a40b3812602ca05cc093017105a6032816882cf01940b346338e8a18ca2afc7470abd15663a385588abb1d1c2ae43918e920e421cac7490729068e04a81a288e301a4238447380d211ca236c06908d943de3a490f6a1e710848795255809643b285bc067216d491e0dc92468fcb1f9415f52538d6a1dc20f8c1f100e549460e9916d80ca45b2927c617006949363558770a497182c3515249899e1dc2923c103012602d486080b2a48b01940e98164a4871ae417d5191861203ec1ff833a8fcf46443f35241809243b28f0c1cd00be478291fc023006211ba91ec1d70bf2082291dc5f9041511d60348474a2bb0a5c8ae52398bde48de29e85c2a3df0444295481b90b6206a8aec0f723ed1f76189805f039a47bc3ee915c9d530a54754523583961f823eec7dd113a2062754c2991d51211640e8844a4670a545755231812a0774911522f8062006c228522d821645d2915c11f00690abe02482aea453074c07451c1a3820b02913c3250e0109ee02f827a8f5f012486840cb8f5e)) (q (ReplayFast.packedGroup 6 0x233407080cf0a5a01a40328063126652a47d981751d8952a649484591279529e47188d108b22362a52d49b1199528e35b825d26f34de41c754a18d6a4d6aa4fc8cd12060e74489549b80ca018ca4d949d9caa05c4738549b830605d47bf5499926a17144975497a51e14b2484c5c51211525615a8086905f1e6c417847f08ba001c03a531b83924c6aa49c307220952463c38274a91f1cec39f822ca91b15cc0b3548b842a522618a8274a4e749cc425548780960212413c8271081521687a846ea907193c9ff548181ca0354107547f8bc60fdaa3ec2270505046e0e5811b02c551ee29f947988521d02a3bc121003a0de40a45475861a09eaa39c055089d51c60e78162a84f509c368546f8b9a304aa36c749218151ae1d389d0923313dc34b8429095d23f646188d70272232a47ac91911ea04dc47e4919826a04cc48c546980ce0a1401580e8a8cf268c04e8980a8cb10d4a31c6050c3d5186219861ea8bf07549de545d8e9a1da2a2dc1bd0376013405b5459894e13629bfc6c10c0a4dfc342545786f604fc1c954558c0a219443c8684a8a71afc3038684a8a31ae405882fca89f014405d544d8812512e1978708a89321a444754478126025c35b825d05fd5116049809706a2510e12882f8a8831a0c81d52958132024c0168019252a1352370c75f0dc150fe11b86269df314243834ef5a87e3be42598ef4a87f12dc25c8faea87b19ac145543781b6033404c8093005a0064a1b845109aa1364a1dc71b0a5950de06d80cd0132024c35a866d282150d61b4840e91f323e449b941f286924c62d8913491f323e44988946a86716ac9bb493181b6036406b8099012a17442ea85c307ee1cdc89a93fb081523e6a19943711f2507c2e68930a85b026404b924b012600b400c86ab28593efe3538fbea87319a41455437a84224daa19c5c911f250cca1ac5c5126150ce0498095037e051446783a1122950c635186a50d4e1bfaa17c44f0ab950963589424a85b114426c542b90d62012a0ac093012e0d64a0a542181260254a1054298b4e4d8aa13c85b0f61509604c80930a3e135aa11c6050c41508610181bca83f026404a941d8a6e170aa0dc03900e5506631f8740a82f024c00c809700561dc417e82ff06a24c62a0ac6b305f94b5e15d83bf0d0e205643f88149f7f026404b92d69dfb3efc77e540d8052035c0b24fbfa81a3d3c0d58f0c9dfb3bf47df5413855e103aa08c52d09ad3ca67e48fef03523ca2a07c099012a48da7a3c093012a06f2782c1ad034e3c1277ecf47035a3bf2a06c1a703523b82a05c32104460a12a04d16902b5501e18d821b05460a12a02c051016d2c3e5908b1308662c3a393c7250e4e1592114c22904561d02a01c74104560f32a00c08f060a1ec29ffc21b054e0a129fec4e5082e118c909849aa7f717e42f753f989ce105c31b8462a7ef18dc2304fe782362cca7e3cfe703523f1a0bbc17702c14fd608282eb016d4fce0ed83c503454fc63a98776a7df043c9f6c1d501d14fae2628770a7d3043c9f3c1d701d14f9627d8472a7c71c84276852aa7c30c6417493df843a0b429eec1d5063a10141f653db8212491a9ecc8b3113d4cae29a932aa7af181431249718c4e25c29eac05725594f4e9de80e9012a0f329e8c4b709663b8a9e7c709279b1e4445353cb8c06181c61a5313a62611729e4ceeb02ee3b4a9e3c11102063ba29e2c68323593ec624484851f614f0e029814ea783196c14551e381a6083a04fd1e3013d4efe34186d2a77b025c19180e8a777046408d8ed4a77339643418e529667017459953b785ba08648ef53b580ae00d29d9c0d501a61e0c37e53b186ae1ae405582fc8fcf0c1419d87e723bd4ebe182821705b60afa9d6c0e701aa4eae142801d22e94ea63828342a74f07640928166a74b15ac9d1c4f908e54e262799388a743076c1e2832307d94e7e1e2911aa73b1c943ba539b85ea0dbe08280b686cf0dbc0698366a7330aec3609058a72f0c741fb5395881e4b0c2ff53938c0618829c8c87110c9054e08f81a2829b054c00d814ca71f1b043bb538d86460fd29c5c6a70ee14e26210846ea70f1adc3b853858a6e15629c1c55927031cdc89a537f8c3e4df6434887c88ab08bc1c7444b8896007c22a537b820e02da9bcc73d0c654dde3ae9134a6eb14dc2ad537386ee0f329b8c5370ab94dbe12e8392a6db0ddc1c9536b86ee0e429b4c4430ab94d9e12c8394a6cb1abc99f53638a6a156a9b0c19b26bf129c2e1535d888618ca9adc7490ee14d66305869ca6af080c20553558e924ca29a9c35f081d4d463a29252a69f050c2ae435b8c1e183401a434986920d6a9a6c6e701d11c463888770a69708040fd80e8a69305141c953478d1e1dc29a2c359081d4d0e1ac840ca6830b2c34f533f8e8a1dc299ec2cb078d4cee1bb83c6a6730d643915337843a0b4a99ac14507294cce451887ca6630d44204532f8f020f22996c4ef0a4a03a2995c1450ab54ca63568770a3a30c8c1e291d0a64f017c418882d22c2467c0058274a64b02442738862a647024c08180e8a643014405a43dd87720f72965c11125953c8607c80ed01ee3c8298fc45f263b486c03b521d83ae044490e531b86120ffc1ec53198e921d1413353178c221a7298ac30907fe1ec440d83d8a627486c03a5311a62241cc243906aa623) (q (ReplayFast.packedGroup 6 0x156c20d922aa69f11149a7487d90fa21a4a3155a58062007c0a755a387362f42ad0c50d0e0d567e1a88300ab3b14fc01a559b90f2222aaccc8bd0ee9565e429886cab2b1d7c32f55938b2a166466255918b2a166465f558f8d8e452aac6c1110a59562e27b86fcab13223438355878ea61b1c3ba5583ab0634b2ac2c11306d9560e3638d24ab030e5c5804ccb8d821b2c665557f862647daabec6c10d963542aaec6c10d96349a2cbc5972ab92ed636086cb176955ee2a08740a6fb18149be9464aaf3015c228557781fe480aabac4f70e4555ce9088408aae30d5c180556f81c6083a9bed37d0d1534ae35f8d2aaadb116431c4ccf8d8242fa664ccc9199d55ae236865eaad31b048a5556787362f6aab2c87f11761dda9f8c6c727e1558e0f589e4aac30d64204555f84460c8416b457f8b2616542bf8cb8aabb164c2bf89f2841b0744106555b864a1bf23c6c0f50f194c1602b9304a4f7095c93d51c1839a470291ac299246949a608e9268aa6f11eca9b54f58ea653d2417c0f9105d50dea0f9436a3ef0a648fb53a981fe4ea28bcc0fb22f10f7618783dc8fcb03c43f2515d860e4572aacc10d116922c607c88b0915f03dc457522580764892051c04101454fde27493f6a7c7044c9f153ef863a4fba9fdc1d727f547a608991e8a5c303cc97042bd861e0af2452c0fb11492276272889c91370c4444d552980ae54a2a8ec4df2a39555e0e98166a7830ca49e0526b83c649aa965c1d72595020e0858082a6b31aa49ac55178c86545aa5cc5a92971431e19090c6a0bf015c227505da0be417423d8e9eaaab19a42375553895e14dc20d855caaa3113c2ac554f8c6e5242aa6c4fd064a03a2946c4f92519552e1a8840caa930cbc20755478b5a44d2aa2c5ad2705550e18d8288aa83086c143553f81ee5242a9bc413007e0a64a9b8795105245dc22f80c904f104660ba8299023200eca9f815b018a02f413c916700e554fe01d82990f7a43f48b0879b04f202fc912553da2d201d2a9dc377079144061519100a3230b6c8c8553989ee0c9434d86faa92352eca48553782ea01e2a9ac215052209caa3ac21928e938f679c8e5702da38f2a99c1811c49482666492091999332636386c119912e66a998b9907422772a99c39b074e26d2a98c439086a2c3204fc039013d54be31394490e1154b63dd8160aa5708541898272aa530ac417486312a4f0874132552583ba054aa91c741240e548630a8034a17f1d3485f8774aa3f1064867551d882a12cc249551b879a0fda88cc64725cd2976111911894b30c4c881409f81da027c0394a538212021a528c18301ea01ca524c6ab0c2e129434e4a47948e2924529823914b1292611a823714b9291e5238a5104762922a8cc36529d60db237cc1df07e91bde37b80e70df1545e39a872f0e760aac113831b0509479e8f38190aa2b01440594f439c7a05d47a155138b0a162c2c88d18aa23012c875550f82165252a86c087010a0354a85c01f08d9522631b9488a96b038406f86b1296953fe03294ff08f611fc7d75493842a524aa54c0e1004e005c26294a9089d54260e380fb1665541e21a8581212d541639d855caa0716e42db85350ab954067368e7108ee39baa7cc30729f153fe03280631c9e53f623b8e54a9f74f3438354f9861a3a62950c6b50ce91e360b792a100e5028e17080a28a2b1e3428a54f7842a09caa7ac6c70c7153ce07b8297060e218c5998795000601caa78c2192209468618691a0a9df038406784cb299a14aa975c29325d51f463e887f8a9db11e475354eb8d661dc2a49c28f292553a601380170e8e1d1422854e78046005c3a48747029d539676584b91c3d1c9e3938638a9c7009c00b84510d6a11327f9cff308fe3fd2a70d2a123e1537e3c4889ea9bb1cec39a857aa9b719fc33e86090c65536641f87daa9af180c30f54b786261f82932c763296d3f0e013801724c93c067808fc303563c42780c1ad034e3c02a6ac7b502b54da629a9368a9a71d343ba54d1894e1a72a67c6b90162136aa66c027002e1ac4357844ea997105c9fc921309255326070802729893f9e20b84929c4f072c7f34e0d9c1a38a470381a91c4d3836a648e0d0356396aa64c1ad034e382aa63c23b0c4d531635886a7095d530e4668921297f0e8c48154bb8026001498f513d8a6244f27b4c069297611fc2428f68a97701a40318e359c6e11dc71a54af80ca018ca575497926a525ca5d89290a1a250c3398902a97752fc3a194c30cce52ec49454c3851a19e44948507256e24b2a60c5c51299258e9c3826691b7236c28688e892a3258c3ae8950a97f19b449494bd926a52ee2868942a9731d74a5b4967851e0a4c756496392ce2544a5b896292cf236c4a888d1296e164c46b4951a97225444b385a1129d25462c5858f12a152e646d88d10b0e2362a5bc06900ca14d42bd496392c6166c2cb895092c7258c2d0894ca96b1aac37d54b382f2390aa57cf39295e05f4a58c1711c4952be0328f3900c652b6721816d1c513ce60c1817f02ea3ce2a55c27b0f76058aa54c6a9095d50ee07080cf2875529600b80250d6a1ae41345499833606ea47ec2e906c923d647a88fca92f1d0c07080cf293252a4a4b8743293e529406e80cf004e005c10481450ee20e541c8862f0e7e4c042ae86b9089d52a63b6866b0ce6) (ReplayFast.packedGroup 6 0x21bab66c4a32ca55b2e0cd85c3093e59dc2f756c983360ddcb13d6752c4e4e32b63c4c903792c4eb5b8b12ad8b10f4b2956c3a8921c32b60c10903812c4e58987590e86066cb5f8537283e170c9a785e90946525cb249653028a2aaab5fc5e312631d6449856a583365a92b5ec4fd22612aae2f396752c1e0f341e4801d004a00bc191822907d603a429b8aaaad2f5a5cb0756bb87d244c4192933a96272c4cb5bc19b2c992c4e2e38b13179e0e644e14b138b8e2c4c5c2541d83365072589c8b32d6e17142e38b12accb21b441d848e96270ddc589814503365992b5cc22f21ed5ade3a196b58ce65ace35d8770ad470074017969aa13710c484e909b096e3cba65ac1bb037a01340a74ca5ad4632942c589f09443288465a858513e95ac606a85eead5f066cb53481f8f22207a63dc12902d12c4e63d8b12ad5b0f4415c933aad5714fcad951498922452263dcc7b0746280aaecd5d91a5d5aa61998708ad4f0ddcb52d10d21ed28862c0859b14415a8e2c385a114255a862858507195d5a7eb448051037d5a76257801f2d37053cb44538d879a4e341e45699866a1c22b4bc01d005e2ea2b4ac5cb18155a4e438888a99e7346c2e58cf2ad23172c677568d8d7e3552b45c6b525012e8e2e285c7174533c6b458cf091674d44b4688b32d1f17142e38bf6ac9b0f8cb26568dad1a4d442e58bfaad1b22cc605568b8b8a171c6724cf19a32172c678562d89ea12ba9e6d62d279a4502b21c21d2c855a260dd81bf020602dab43c01d00661132b42cc950b8e329a5d0c59517415a0e56f83a51701537e3a7860729be4502b40cd1b0b3e32cab3fc37d078d59f6617859317e52ea60a79664973f2e7c2cc8ba898f3302c5d0c59917d12e665cc8ba113fe0e6463c567bac8e59e61cd839f15d559de06b9626ace713d42f754118126026406680db2821544eb2983c693e7009411682cd01d115feb39857f13e62874a898d0cace759e4b3b9672acf3341468c858d194d59de2c18599196959d604a802b2c1d59ce66185811a7559c63a6874f188526d62d1859f136922ceb339351116659be5c5966d8b8e2e12b35c6070d7e1a1ab34c7511711599e1bb8145072153ee28494faaccb59241e4966383aa06eab30d39b081d597e2db8558acbb0f241e580972ca5596e04a8097079527ce2d185890b3e27cab2cc0cd01ae083c7a35657832e583ab29c37d06fe00d2b1dc095012606fa459c8b30a6e507c0cd85e70b864d4425780332c1e1ce4b1d964b2ca619c4b2ac9bf073a2baab29c399072e19c44c956518ea22f4ab26c3cb0792025c39c963aac975934b25564f87c6102ab26c3f92c160e644e9564bac162f7ab24c1bb037e040c107564795fe0e5c5ef564593920e645ea564386320b4ab1dc3e322560f2cb1cc3250f0928463a88c18916714dca0f819b0b8613d4b1385ef2c7e58bc2ac855d0ada04f40a19637116658e4627941f129200d425185c7142122ce29b819b0b8613d4b1f855d0286507cb1385ef0ab215b4b1b813d0afa58bcb1d88b3128a00d425185c7180922ce45996418742171c4e148b3894600d406f945d2256227c1e888b2ac7714dc0cd85c309ea507cb1385ef2c7e58bcb1d563f888658f620d84aeac77589461754d38d82534ab1cca3707423582b1bc74506fa183c3a0563587422752b19c1ff081958c63579280ac5f14d42d48558ac5b1b1c383562b985e0e6c5ea562989f611b2b13c0e303c644aab12c3a11391588eb1185c50b922ac2b11cd150b9a2b02a91c75f2a45588622c94f4ac3f1434b0ec7530d8e444ab0dc74d18915866394838aac2f18543a05615809a041405956138ec616dab08c3a7136557c6b0787390cbe57c452e83270795583e1e683c906460b4ab06c3a11395582e1cd83a1137d58262cf86212c0f43143b448698e8e4ada401c80310d20e2c5628624ac0b173c60254738a6e51ca508c3a11421580e16382feac031d8c3a054738ab24dd463ec41b28e52b1621681310ab92a9e63e8aa70b8e2b1263ec5cf0b9233c254fd6010b8e172454f4a7b94f631f42e78a8094f7171c2e48a7aac0333a42e78abcabff57fc67985cf158d57fe2e385c9155133ee6a685c719f557f629b95fb80ae014c2ae53398d664ce2afcc68522be534aafbd5c722be57b2afac6b1250157ce2919142abe3197c3348282abdf56eca3155ed8d961d4c3ba55eb820602caaf4c5cb154d2a8e2e58aa2abcf524c76d55e5873629d2af1c8a710ee18e2af0c6070d9655b2aefc35f081157760718206abb7171456255d98b8a3562aebc5c514d52aae0548aaaabab0d7c39155d3a24a103a1b0c73f079d0d361b0834d01d157462e78cdcab9f172c54f55cd8b9629eaae5c5cd0b962992ae4c04f017551e621394789a73160c2ca8d38ab8f181c36586848fa71f4c12055c587ea44aa555c14f037d2a762e48a6695372a74ae28a9b0b8e2aaaae2c5c90b9e336a54ec5cb0b8a173454e55c3809e02d2ae0cab50b9e3392adfcc7b0b9e29f2ad1cc152b462e1aaded42b071556ee862945cab7310a430d557589d655d2adbc3d1081132de2c18599196d56d621084f3095d56ce3b08740ab631d6c32f55af83da07a451655ad8ec6197aad5c72306aa19ea4f1c3a113c556a6a2993332281558eab18a82ab4f03941fa498b83da262a915c0990ab2)))) (q (q (ReplayFast.packedGroup 6 0x66c2e185d32d392eae00c814f2c752e8e0388e84973f1afcab64b13815a4a0439c873f0336170c26481bd0bf244d252ec8672b11278e21a952e922324444f149f3815a080cb0783cd037a00749fa840e93c7066c886960f071e5a8a4dad6cf05cd24763aa8c22922302b40cd83c9079a0c8c2eb854891675524384458983360f241ef83e10a9359d4056819b2c1e448401285d301d1131e5d580ad03365b249c681fb19690fae1f5819507910fa61f49639078d0f2e290851901d108ae2ea80ad879622cc61383cb116608ac2e28d1d116602b41e5822b1ada14dc0cd85c309ea131c0a291cf176108ae11583770a920f2c459880484572974b538a5d0a920f2c45996330b8a171c6918cdd045659dc2c48731256e333c68f4805ac1a2e322c4cd390b12341a2a4c3cb116602b461c43cb879630ac48e89110a920f2c4f183710e7e066cb3b85c30bc2131c5a48131100924461e580ad03365934b15891c8a9327cc4da83cb13c60dc45898c0b0a92152c4884b1387962d224f9c3cb13c60ddc4f98b9f136b27ccb1983cb13c61ccc6058c310b96333c5fd92b71859247658983cb879624748e783cb015a311a48ec9e306ee0f2c5c84911847656f49eb43cb94ba0f2c48889e306e21cfc0cd85c30bc22e8c2638131123a2014b4d491d8e7e17840cd85c3098e1244a0785e30c0a0ddc4da8b972bf257dc66786bd06ee244c5c7891d17252e8e4888ba30b8a2e9e1d089c49747278c48883771746168c2ca89b69747278c1e585e312220ddc39985c517462ebc95b8ccf175929764f183cb06ee2e9c6af43cb93c61cfc52e80ad2c96278c1bb8d5f0e7e59dc2e38b85283e0ddc39c873312260f2a48ec7330ee20dfc1be873d028600d423495f1078606cc38e840c922324744f989e306ee0dfc1be83710e7e02b40cd85c30bc2131c0988143172a507c4028911006a128c2e38b62900b08ec1c5880510d6508a5d3d65906fe0df439f819b0b86178c2f2912b2b8a050c06f80d3006a083c25180b7037924764f1891d0e7e29760cd964d2ced2476a01891c898f15740df84c72aa524764f989e306ee1ce4399873f015a247448d96770796171c5d349e3ad2e5a9c52e96a507362974b52965513c55b7e3b187412a43184ca905697adbe5a5c056822b0afd5b7eb1989f32caa066c1e483d127b230c2b53c22b2d4d5a96b52965517155b760cd83c8adb710f42ae56d98a6a1574b6bc057089e5b560198264ad370e844d15611ac222e02b2ad69b04565a9c52e965503360f24b6985890b2a3022b69c3d127b34f64a2e56b78b8a2e1ab4dd6d32d35589e0cd9626ad375adc0cd85e32d355adeb539654976f592c5ca4a5d976e5adc115d67503364434b0783cd14ba08aa5dbcbb72da7066c3b99626976f5a945db9403815a592a5dbc9f3015a2edc0cd85e328055ade4f996a78336500ab4dc5e52719500e1e487470a6e59dc3c09402ad1b092412b8034acab1714b198c1693e702b4b2a8c2e8457066c1e6822b00660f241f0853d0bc2170c4f9911f095d357e0cd96330e7e0dfcb3b940f0bca57140698d5eacaf1ac426d56558b8a02b460a4d4b9a96171469047a190461e8243ec87d175158ceb5b963317aa59541cd96af2c662e2ab2ac0ad185d58ce2e280ad2d5e568a862c769218a508aabecbd1074e2712373c6e7224a52e6b1980e8955710e421a8c9e8797066c29b8aab0b864d3cb6640ad815a22cc61380ad079630aa8afc6c72a5d2eae017965687971d0c0cd8bab0eba178ca07853d280617842f2923906ee0dfca4b83cb0e8614f40cd875d28060dfc1bb85e10bc6179491c940f2b8a034c89581651abe52e4b2a4d5f841e32d25d5c19b015a1d0c4598bab2c9a5a9c3b896d32cee1aec39d873f223e59d41e483cd2c1e0f441f083df0572297401280e909fa13e4ad88bb522be30c25dad57d2d1a357a5d5cbab015a59125d5c0ad16275abc5c540ad815a5a6c5d58b13116659dc29b85c518192eae5da8bab070602b458988b32cee1cec39f85370b8a5b4cb6a8c10ada7066cb3b873f2c1e14dcb6956d583360f3452e82b907920f841e8960f221a59d43a187710d76447c4f984fd09f2457cad8955c976b2c4cb3b853717695b4eafa96a2ad9717146984bb58b8a305a5d5c0ad2d965abc58988b3033659dc39d873f0a6e59d41e483cd2c1e00945d595f517452eae52e82b907c20f443a1877103361aec88f93bd254e13e4ad885c517562ed48af56cb96265abcb3b85370b8a2ebab62c0712cca50fab5cc83b10d95a6eb57875d0e86066ca07853d0bc217942e19403292e0dfc1e5c1652caa447c07483df2ae60f2ab2ac75d2b6a12bc2bd801f0b525a6ab17d1a92845457e5d4915f0ef54e769ce8686a9731d743a185352c5e52e40a196c5280542be19a84032d5a5ae4857512b8376592407181d522555596ab28ba8a3c759541cc839713252ea6302868685cb08ec17296cf284502b65898743033602b45d4875d0a7a17842e19403095e0ddc1bf801f08365a24b17814e975359dc39f85372d2d02b60cd8b130e862ea43ae940f0a7a17942e194970946500cb2980ad2b8a478c0de5403a806583a5d4c19b16265b2c39f960f003a44342a2853721ee2ea2654c5c5195159de0cd85c32cee59cab4bc19b221a43dcb4b56d18476531c17296cf8fea) (q (ReplayFast.packedGroup 6 0x1bd63af86f50f095cde089840e982329c42e68c10ae6b0154226573386f60e42b98c11123895cbe1178626ae5b0814b91534d97b60e9c4e74403866a100a372c6e526995cae12890f6ae535c8c3c2840b2e4f1024b92c31f27d15c8e1f383e501d15646102840c9237246c2e89591195a167c68a572186020bfc1a382d695c35c841d083a915c15c864db839f133555c60539570ae3f034c06a86fcae3b038c07286fcae371a7c863865eae33024c04c84d8ae2f025404c85c2ae2b025404c80d72471592e3a292b68203040405b562ba1da0702b08c20326a53296652906708023fba5dbd62b1715254e5db964b2c21027e16f809e91bb23742cf85a311a5237646e85a512a5196632c8740ae27080c0e049bd87aa26f2b88c5c30bc207740745685ad0a17142e58c96abf307fc20745958b2a57e2b1cc4492c715c3e0ed81bc8dc71b6437182d6aadf034cab753c3838206f408f93c2ae1b01540a7570b8a7e10aab41c25f2d055c265759707875226fab82c1b32e0754ec0ea938cadf307040de813b2df15c0615d82e2adff014c13056fd888214e42ae56fb8db21a7aabdc7632af55be604a8034ac67025404b83cc99e758cc67956e981325ba2807c05507293c7e0f183c89e2f3c5c8298f2305be406278bcf1705b60b8478f4f179e2e0b748074b3f87aa2cfa5adcb590b8a2d6ab7bc4ef0bdd0d960738364adeb0c6418f869eade70c6416856f18c0e1b2c96b436581aa0d92b77c21d05a95bb61ce8b949e873d0c0bf816d1cad5bae0ec812502c95ba620d8034adcf039c16856e586b20c02b71c32b07ed5b8619182d6ad9f0514b66c55d18f31cfc1c8459598f2167c2ca55f1abe21de25abc2db16ad25b64b285c512d959ceb3985c2ad930cac380419389f211ba097c1930376074c09756c795e2171457a56a78946134ab52c4ad26b126561dc8994acef0414b3b523582ea48d2838ceab20da11ec83856a3ac5a170a2cacbe517d216545f95683a19659e4b4153cfa79e2f7ab4ec3d517715a6e43c8686ad2f1064b3c51f3a3e62baa810d06720420b6c82b568382760e42b40c6a30dbe0b42b3ec13b006959e61bc837b006958e62209638acef1c8cb3ac0d301aa1c02b2ac4ef0a51591e19482848b3b16744f885a3194d16762ce859513e953ce02f94f2ac730514b1c4b0b96165922b1cd45707260de401a4c6f8a521c8a636cc6f0d9631b2b19c5c50b8e339aac9d0bb006a04f42ad4cd999b2564cb4056278162135ab06c9c12c1716344e34bbf87aa2efaafcd67d1829336666c8d370b263582af8c75318815716b388768ab7b14248554ca587f60ff47f145978b2e3292ac4cbdf2b03274c1d18afeaacf0e9c1d28992a9532f841d389d4a79f0f545e452c5a3c62b7a090c12102461d0248ec74d123949260eb85eea2274ff48414b0b83ae06ea573cae72b022c2a69cc3731781343e08f81bc9a1b141c6864d0b9976342a686c4310b264272685d647172932eeb3c968298ff0f7c9624c7598ea32ec2cd8581145531d66878a1f0b1e32ca4eecc7513ba166c2c089e098eb31fc639858f13bd27764ee858518e932ee65d8585140127ce3609112898f162426380ad0afa080c2ff819b13e606f4399924897570c7c3c244c7898e2eacb33940e996f22dc4339462975702b426385890ba2284a451c59911452e6e0148baa9427284c2cc858317cd284e5f2858d1811246e65b8cad0b1a342a451c5a51425131e45184c7176d24462608770898f4a0411585890afa131c29b9627279e500ca548558898f08ac2c4857d175a131a451c22b2d911f0645187c10b3616145f348a39a1a28742c78cb08f8327fc2c08a288e27066c9c6458992221d1c3e08b9b0ee2162448d86bb0e2602b410183a1073e4d4c4c947138e2602b410187472b7a169cb348b9708160f443bc88b91146517248dc0ad12222e6c10187470ee214dc69c4589973602b448887470ee2246c2c486bb0406562405682030b5a559aab6cfaf1c9e11fc7d55567a6a6274c1ce8afe8b1302b4ab385ad128a162248dc9110e8e2e6c3b887c112361aecab695bd815a080cac4c5ff0e3e103aab6c0ad12221f042d68b949237246cab3c0ad0e8e1dc410185ff09964e1248dc0ad0b5a246c2c4d3cf0b11552696f857aa79f1cfc9a7819b279d2e6e5cd87c1281d53263a68c4ca81f582cb0854038336170a9fac6bb228d2ebe0fd81b327192e6e3e08bb717362eb45d79626a7034e042ad53d781a603441fa53cf8e7e507cb6685c2999f08ec11c8adc975f1f045cd90e9176d2eb639c9134973702b448887c10b5a2eda589c41908e11a1630286848f83599c4884713815a080c3e087330e721c4c3b84911815a2444589873f0e661dc45d780ad12222c4c39987710e7e080c69c86ba962724444f9c19b0b1227ca3e0c0ad2842080c1f583e3078e10341a782d3004a1f02488cb1312220ddc5cd8911175a244458980ad0baa0ddc3b3964b172e333c5c951cf874e27c25cdcb9b07362e425cdd567173544aeb46838e9abf14fca3d842a9a0f1b049e7945c975f066c2e194c92842080c2eb85d32ba51c4e1f1840d0e261e125d6c733256e2eb2589c91116262ebc6834d3983365b1c2e14baf815a080c1bb837f175d341e1bb8bb697634a3c2ff4baf833632d2589cb13175b0ddc1bf873f015a) (ReplayFast.packedGroup 6 0x4a92b4dc6b508865c62133c01900565a6c133583f81fe1f9ac1ec0d901ae0fdcc1b5715924a0e9c4674021a83e0084049802d00520064015814b2df2053ab4dc35504d1504606d97149e974dcc47c47efae020aecb4d87ee9e031ad4a084e799e023d2a70ace79307a383c16d8e14b07b0b7416f8e7ab077036406b88f907d94b5606692d4a5b3033496c53b9a7723922a18c0db01b2026404b94309d133a243418e96b073155c2285837acb623e29b9c097012a4dcac1ac3e311f139e67098e7905c23a62711ce231d5e0b847434453805a0064a0f8452b06705c473758318d664a02a82c4432a0a4d72b0bc75f2c2d60be3a8982caf4f00c42a18c81af4e170a53ecc810b9229f2c16d60728c5576e360874d0ed2341cba388a6956b576c55a565d806a0684b2e582b812e02649255829820a02d29c3c745270d609e12882fab04b43dc9b580532e4d46e632f90f30d3907de8dc81f6b0471d143a38ded22d637bac10c5c5185d607e8e481c0b03b171451a4d198b923462c0dc9b3138a04e44c0581989421a72b19c7332c6623e2c0bc65f0ce9604602884d6a973197c33d5321873e2e2a8b2c307068509de10a829304ed2ece3a187491a152b965d98ae5046e2cf25d3d73d2971152e1cf899e8303152c0c044c38986041c275852a83031d1c3a481810e861d1cc088747174d26de8b2861e830306044db521ba43601e2412c829104913362669320b02b0a2c15b581381f25cfac08c1811439603e017828aa2b703fc8ad580d86e60aec1df562fac5e4e3ab93c2cb059e0992b5ec3e32d7a44c4b93964eb0170d4c1805747865e5d1ac04d8030cbd601e193914f050608941c758058ad643cac01c32728f960061f18408afff14dc2ad97fdaa4a170abfac3d107755fcebf985992fe95fee741848120554a2600e9288aff30de41c749b9ac4a26e2bfbc48520dd5fd62ac8a14ae4b13f4b9257f38b3242cc29a8a14afe30a7c15096c3ad86189abf7c4fd09ea4c5a78fc1dd1e3d5ed602d97b4a0770c44186830520755ed602e80611ca11f460e581c51c85090607b8305042e00f416d829d06761f441204827af660a74bda4101882a1254413843a808b011408057eda8ca1664b0357eba852169cbf4c0550ab15f9e3608686afcb13f4be556fb8c225beabf1c51f09a55f8636c9316afbf0c4c13c57dda2360b4c9b5935904d15f6e1938282aa9f13a4aa757d989fa1bea7e0c32505ad3bfe2768472835b06b40d581a71e1d06b677f81ad1f813d2e7a58ee4afaf3d240d48f509e973d4c0d48f4aafab3b8c76d8ee509d20854209847922fd1f960d587e495bb2cb4572823b15b95f4e11a823717655f46be88b8d046a2d2abe8c239046e2cda4acc68312b15f3e074802b05055ece01e97b2af9b00f403a57cb86561bf2be4ce4d27e63922be3c1710306061c72b5313852e4c4abe2c02f02915f0e11482d0af83192414257bf8ffe0ceabdec2dd060a0ceabddc41f089d5ee63189786af6f08a488d57b5a3da0cea8dcd1b900e55ece14e8072af631f3c0fa57af81a20394295563d89d658f2bd6c47f1e7d5eae0d197a180365e82bd4c03100361aac354844eaf4f07740d157a583c205aaa58c17d03ca3ce4a58515b8616456c9d447e7842e0b6c3f357a39dbe3b6492e8edcaf4300c4227579d806600c4bce579f8216103abcec381240d47760e391dd02b55e6e10a8274af3304340434abf8d5a4a024c4cabf131207bc542564984460c84141407f823a01fc0b252ab81a645d2882d64903a606ea646c047029d2b1e0b5816901a24aaa546c4f3084211d253fd32708be28de0068013220927b64f681ef03da26124f6c9e103d629fa4c8c991191a27b40f58a8c9323264456381e9146d26460f781ed13215e5e20d962caebb1aa4bae5795a3920adabc9c6b305f55e463648774af1f04740b4578d86520a22bc5c1df02d555ce63f9573267514ce2998014af13137c289578780ae09a2bc2c14526e95e0e3559280af031b0452e9422a89b1b1c9c9977510ce0f44446944caeff142421994498e0e512430f577daa564a7694e83acaef707540848208ae93446c2045575880e5d2445346ddaaea1b7434e577990ee22eabbbcd0726830f449a05775a7e246a49c957478c0a21ac43f97470c4122ce360874d08160f449c788bb0f2222cabb9c80f07795dc602b96e8aa7f0c1ca9f4ae795ce2e5c1cb8be0aedf07440d1522181fe48823d6c05b0f595db61138286aed7193c86b576984c25d9e9b5911aaecb086c1415763812e0c84074576189ca105c22e575f821a17dcb2a555b8d36556abaec60b0d3d5d6e36d869eaeb303dc03b532f8e72066c997575789d208548bf575192265d2cba857558d021beaba9c6a90ee15d46a4b8944ae9f2514ba6c9132e970e8446657498f22512a3c4c3730f115d1e5d4822f05720beaba2c6790d524a029a0c32f0811465635693408edf1dbc8ca53a986164ea21eec1cd07b95bee35396faae8702c4986535d8d6a4d72051c0f1014551663559458aaaf0474aab57418996451a8c2c05d23094c560e49314a9c303d4a70519d8c6e4fe48ce8278a2ff18dc8bf9488ae7f121401f8074a6271f7c3cd8073000a09d2417c16f105e11fc87e88890022000c9894e27811a389ab9ec357068e03a2b9dc055221e052ab9cc251071d))) (q (ReplayFast.packedGroup 6 0x9ec3ef90fd02ee5e6e8758e06809718d477583030096015c7038ed9279203e424497cd0f2a45dcc628edd06423b6c149979ab18b3b6431a82b9317e3b6c18d82811dbe0be416d98c3853a2b5ac60c7030e0a14b477455e780b622b4af38862b17f085c186829304e9459e8b38076a417042c703810f1dae044c77480eb01a662fc76d920b31820a2a905c0eb0216381c0878ed7317e3b6c069920b1dca630c145520b821e3b5c0858e0702de071c047805b02263ba407580d501a211fc41797cd0ac21e543cf879910c6213418783111dc23bb494d87830e06482c2f758c38066035423758c19b3a137c2708ee71dca3e0454658bf838e0c348fb587982de61e2930c30505b6209c93091deb17b192485b58bb8d36170ac5bc069316d62e68fb8edab16f62141e284f903c64ef4075832300ba024426f87b3108a62dc775928d0ad63b8c9e8846d082a1254019868105ad62de075805d09be024406587cf02e617cc0fa83f9274162d62b083152a5a62ce3d795351db161ae0078274a48f0a34086924730d50126024986ab15b193c9d6846eb13f018c08580e8b13b11fc2408ee930c717dc775575f876e06940d1550383920c24431430f811e0c3c8cf549389e21e0c2fb85eea76b481c9da478f8312627a22ed2551dc617e4a498ee50212540c774847709c2104c030806321da006400d91e51da66264a878eed1dbe4a9cc4e80ff31623b8422e892b039e1e3aa81d75f21ca57d4a815493a74a15aca8693b38cd616da28bc06109be024407e851708ee11f47718eeb01123b7cc589893233e218c3d5882d237620fca49451781fa105c03084df0122018ca878edf3162145c420884b233e07240e381c51dc23b4c76a81252766618cc4fd1e51dd54ece04a84df0e061c1477692a727661a0424d4517905a5d842b08517038e579e0e298ac8a2f145c8838ed88a2f62c4030809109be03f443187f7065e105c416845f0c6a46ec0f2851708020a6c8ad8b0506863bb4c598406a927137c04887f7220e3b64a498ee5082e579c76b8517290e547477155e78fda627aa49d3a50c6a193caf34517b1620a3415685171db63bb4200952b29260d0c770863531671c0c94d58b186060c14183830b1dba3b6c7768223055a5f02c57c40103e962b676993a71da962ae27e8eecb1533b7c14e80ff061661d4382940b067e629e16d8edcb14b059c76953abb1323bb408483290c920ab49d55899b142626476f58a3876e0fdac50c2b514a5626608495111dc6104cc4c90d122ea145c774589982125444771989900923b64c348edb055a021ac34c28f30d218dc418916129156266084856131323b4cc50951108263b8ac50c10903a6059c00d90d122ea3ba428b82b51dbd627ebb0989d8ac26264769989b83a605aac4cc5610ac63bac92a85f926e216c2c4bc10900c64f9ac39c0f900ed61c68808ed88fdb11fc23b8e0724aa3b8a28bd87130e6381a006c47f110a481400685171dcd0d063418305011e4ebc16d87ed234a20743fc87ab277e0f5c1a054f1811e53c2c4acedd27423b52c49c1c7038a3b4c76a856f274d624614782971db2381cc4787af1dd1623ec45988da20e381ac45c0ff062a0a5cc44c47f2a9d58f625f963c91030a3c16d8880a57b078c2778063021a4ef41958783254e026438a92bd0a561aac37e5887897e3b8ac42c5bf1dcd620e36884b10d0212bac40c1cd30f561fe3238eeca2bb4574769587d9da64f243f0587b8b7e3b52959cd9d0ee1145e27092b3110620f4416884708be48842088013082612c428b8ee2a567070c185870509c21b4434092b308be20b44259221096258b42df80311daa072cc3cc1651da54ace6ce8411082658b49f58ee28a2f13d404c830b0e0a1384b1685bf0d023b5498281cd038a072c76c8ee11dae3b4c28b8edb0c6e0a3c36892b304e9145e03281c30e0a03fc19380e90212381c1509873235a592476e400d801a0c2c38280ff09c201843d99203109a145ac3bc29d1db161d676f9873861603fc146847f2a9e3b6c38284e1054e3b6401e80770f3e213491085178b8e145ac38c30b0e0a0a3407f82ad05663b6c76c86372eae522c23b91bb1dc61fec92a834308023b5ac37c1df02d605942b7801b1dd611f42408ee930db4344703586b85223b62922c109248961a631b841309d2118aa0cc6452831029e05381c0b0cf1ac4a2d586581d21b94277872297432e84761847f21392e8623b847b1d9d16762ce8ba10b4a167c50a57f38b3e5fcac13c05302955e263598355304d52ce5eb83d517854f3e5ec83d5178946de2b885690e812cfe5a08b3f16a93e062ba8577044d26f64de89d49ce746dc73981751f0146de0c494b29f0b4f3c6274ef381ea46da777ceef05be0b6c7794eef9dde0b747c24f7b830605d47bd4f73af123dcc25c8ee8af1312f42598ee6a4e703e49399788b0c713842f9847d0a2d61860268150b0bf12ccbc48683109220fc24a585d853201eac2dc05502a15e26259978884cf099c17f5859809645d2c2bc35506b22eca9dfc311277d61561e681db078d614e4df89c903da26024dec9bd137d61465c58b490476309ac27c73d0d32546ac26c3d5178152c6a0880e8a95b04ac0d14f399e7252c4a56584b803a61260198450b08f17342e78cdeb08b14d4b005843828a58eac20c099012e) (q (ReplayFast.packedGroup 6 0x502470380811dae47840b897cca3c35f340ee8ed503c63b840ae8edb23c21eec0ae8edb281262cc7035409a812631e0f18ee0a8135024be6c1e11da55026be6815d1db60c4c0e198c728123b5c07a91f6b18f057476d87bd22c20a640ae8edb0386038ca5b952b242a03dc76c8edd1dbe631617491e88e331c642965617a2d201ea40bc1d503be3b5c0b78ed2830b08a416b415d830a057476b808103a6585c703415d82ba205c0c1818582ba06141558edeb1430394068852cb12f03ec07b97c19dae02047034817855a381a0c2d89702ba078c77082a71c0e5f0440b81c3030a3b62be0c7952f82625c7035179860a0b6c8bc5897855a0572be0c15d05560a9c76f8ed901ee5ecaa49cee321b23b92a04c1d303a23b4c8bd8ed4932b07540ef81db1dae524c769418581ee0fec184882707b20b6416d8edd076e431a0bbc4731dc905760f098a11da6625c0e180e31c0e5f344ca80f502ba3bac0c2817721fa1e6c03d8073090200f477292b5a9063b62905c1711dad265607182831dae075477081d11daa625c1128223132a3b720aece07312e03d40b794091dda5f0410d82231db23b7401e80730f2a1e743da87ff02ba3b848c892b482bb070c0ed920b27760572a04ce0702de03d40e1957728120004001803d230a3b6418591011dbd50260b7989701ea070cc62807300125022c62d7cd00b6625c0e180f523fa456476a831703b63b820c2ce07312e038c77581850ac63b940ee81d71daa3b5c07a948323fa62b601e8ed8aa170394068950b22e9625e1469897051a62860688086b13313a477658979c0e038c141821b0d915f0607197c0932b0f3c4ca52b5a56a3b7a0c2ceeb279206140e98ed6af9b060c76b81d32c2f05d4769557789d2139c77298051dcd54e63ca87b5260d4ad607280d101c61c5c32492d30df6502c95a5493a3363b529d6c2e906d14abe0f28ee122023b7c20383ff137d49169548ee282b3088c76e808f04363b6413f8ed3248a0c9c0f182130c6a3674035920b1dda13a495793ad1dce056477493c702263b5c76f829d11594eb61118225064e078c2dd9617275716fca8d52af9db23b4c109802b004a007407484ef09ea3ba47738159245345d47034159882e018401e9205116220ac0ac8014a41719241118edd04363b642b08033005600949148ee50ac63bac27e92a70f06078c90593fb29260452922c2231dba086c76c802b004a0c4477690f1254d48a627d8474a1e30c4477683051dbe192490550b183be059a3c5c283005e05a2364c29f1db1126e087922882c30a3415682ab054e19247038edf1db200f40b08ee508fe1384c398795237e208c27e8edf06521bec34093af1dba54e41d9cee7082e126a0b0c03d0c9213fc27d90d702c23b8c340848530e61e548df8823275e3b74a9c8ee71ee6137c20a849482c30ca427d86fa81ff0264953408182c23b9404080ff1dc1058608481611db60ab4c56801f22e9058608481611dda446419ec01f21d5058608490e11db2294c14686c91dc254ac8dd87fb0fbe203487e82b51dbe0fec9d48ee907663b4c19e81611dd50ece08490e11db2294c14686c91dc254ac8dd87fb056a3b7c1fd93a91dd213b40e98579255d05867708179039e0ecc0b085fb216103fe9d58edb01fe294a040d8991dda1e2c76d84fd01011e2e084878b055a45d23c5c2ad003a0c9c142864f0c923b94c4c8eec8d934eb4040445da7123b9a1edc46f08323b8a19ec1cf06120fec22e8e0701ee47dc0ba82a11db6465c40d87ff07b60f6419d83430ee60edc16c8703218e3b74047878b09ba1b2477683290cb61bfa08dd1191dd903fe08490e11db20a34a9591bb0ff60ad476f83fb0626626477680ff1dba025c192811b01ca625a08dc325012e042403190f081ff04248708ed905b60cf419d870301fe439c77440818212018c0ea811b1dca6264776832b0101046e031810928be3b748708ed914a60ad476f830d042a0a340ea82730fb646949d795771dda1a0c77390f30ac24e2431a92451da6046cc3d53adaf9a3b6c156864f27595f3627984ed00c604240ea95771dda5f34c508edeaf9b0c5408490e11db208547738ee9052a495477182730fb6547641f951caaef0cac88c84fb005a03a2a55d8870a55509e07380e30ee617bc2f885fb0bee3b5c77583ff02e607d266cc3211dba023c18d8edf06523bb402e830301fe138c38287b30f5620743e186d10d063b9c2df8ed52776246e1dc81908a2b3bb438284e301fe18d418180e70ac2246c769805d039e334476d83211dba500442d86d10d063b9c2b5851499a3073c02e8cd1233e46d48dd800f04f53346004800b2955246e23492928a2b11a415c86cd1dda158431a808f0606034c2bc85d10b7e3b4c76a805d0396246c76f85152caa58b477486810e0a03fca1345158c6a16fc76a891b1dbe3bac04783031b3a12c428a89111dd1246e181831b1db6086408d45158396017438280ff123614542d08e26823709ec3dd811a92371c14abb46cd9dda039c06984e309d23ba4772856b1dd61b34b7d85d10a591b362b593630ba2178c872866719b21b3448d8cd11ab2164c69748819da6072c76a86350ac2086477597cd1dc20c7476f832b1dda1d8c07380df01b236742bd84690b7e3b9c34188811db2088401a812b21f55f3618180d3039e) (ReplayFast.packedGroup 6 0x4b66231801304f54af68e08edb00be049476a808d2356073488487b122c200c42388ee50c6e2964a9a989105323b6476f928b855e381a884c127024a13a42738ee51dce442454652478186491c3b1816aa48f3bb40928ed5039a0f448e08edb00be023409481272356045c0178d9d0e8218448f28edd0772491c907d20f0195491e09381250062138c2748ee91dca4424867520f8f8e06428f2c3c905ad47862778ee8a3bb0ab4703865d855661d232ac6550cba1d028e0c129024e00bc8e0828aa38b0a9c76c51c19b3a030c0b587632367190c3a051ab860646cc776802f2356192414551b386163b7c8d58303005e0aac1414659805e4f02329c28b0ca619628d5c3030062006c0118029005e030c76d8315060e0c347768edf1dba46ac8d9965323820b4c1a486fb0a8a3674a0c51c19db60c3476e83131dc246cc1e283151dda46de2a298baa3673b6c1838edf018600a418191ab06263b8401180e9061a3b74017911b06ae0fb28d5cedb062a62aa8bcd1791b3a3e028bcc03308e1389e3418edc9057138c27484e71dd23b94773809911250aa685b8edc8023073c3cc805d067a0c3c76e879510520024008886306260c2476d8edf0552381c713882aa1a717240fa4e278c6a196c4428ee485530aa4324940a96af0cf46ce973f1dc6481c03a847f09123b9477595170c9e46dc23847bf839e017419e8001000e000c01e815b1db21efc8c59407106618d44428ee50cb63bb4582c4e3062e467a3c7c05f04320cf414c92fd242a3b548dd830f039e3b4c09291e50f1e4a1c7754ad7863263124cac2972eb1212631a86371db620ae155940a8fd3044ca4a45f3863e4712288c7e322ee20cc3ca845f000e01e20f0c31b05560da427a815d1dce4814415883f03c2140644e8edc83c313d4773920510661e7c23f833d05d23b6401e850082bb0cf4061863502ba381c23f81e11db60c6c1559407281651a414283691db23b7427e84f504260b6401e8eed1dce0c4434182bf0fd21e64280c29f00ed07860ae8e070c6a138419e8061018618dc77684fd063e1bec94d86811dc2076490880e91dba025410c91c11da9076618980651da6073c8fb415d8186020415a8ed725b2145c77384f5241a627c76d831f0c6e3bb2041c0491dca020476b84ef021a020c77598930bee14b43d787211db23b7c14d80811dae1c8476f80fb0e2a3bb418584e90f5e3b64381810d00c2018c061815d1db65d8c76e808f05b646aa0aec7211dbe1c54776830b0f5e3b64086815c8107043427780491dca018c06187af1db2020c76f82b501124b6477180e9241a104c23c831f1db63bb4923975681071ebc76c810d09de012477280811dae03ecc58808321a60a341568edb0802057477692bd0e2a3b8429681c92a5617c4bd887de82bb020476b8401042a03ec03180c329121f7c8dd87cf0ff645e41a18edd31824ef42f88ee1039207d2041c32f0f5e3b6408684ef00923b940408ed700c6030c771847901063b9c04c80e908020a6c0ae8eed2faa0ab41938407160905760408ed708020cbc76c92bd064a101c76e82f916ad020e0248ee51dc611e4c5880811dae03ec19787af1db20434277806301860a6c0419763055a3b7417c82db15ad020e77284e5012201840408ed71db65f5477692bd1dc20724135952a8093012400f90d1003e020c76f80811dae03ec2108ee7012210647718ee91ee6137c0ae8eeb0be6120c288951d10910576c5880811dae03ec9d298930c8e193c7768edb0e0a017c4318401052a46ca024c1930092046e3278eda809313e423685791da615d42b081930c6a020476b80c31b3a0574774811b067a191c87d8eed062a389c66881d91daa3b841468049078645d4069947e83b3064c31a84f908da15842bc8ed3038e0764770833d29e2389c76e98b71da9046e0ae8ee909c6046a0ecd52d2fbd057627c846d0af2046c0408ed71da6071cc5a40c38386057476d91e11dd20cf406189951c0e020476b81e103c607747698ee11daa4eec189808d23ba461428081d8a3bb078476989951c0e020476b94091dca0394068817321d63bac00f928a932b030c8f08ee928123b94138c489090a3bac9468ee28187478477480c309be3b9ca048ee504e2205ec028eea84e3478477481e31dc2078476981d71dae07749dd833d0be605cc0ecc3fd23b9030ec6391e11dd20cf413888171c0e5f340ae8edb23c23ba419e80c303860c4ca048ee519a2440c2b0828d2a15030e8f08ee9067a5024772815d1db60394048808d01863b9c76a842103b2076c7698ee119a215842364817902e3b5c8f08ee9067a2654046800100123b540ec81db1da63b840b7953d260d26560ae8edb132a0c4cc634995a3c23ba419e827102ba3b6c0e1920e902f4784774833d02ba3b6c0e1808103a607547038ed32afe3b8219ec0f901fa5f02138c63504e2381ca048ee501ca034419e846e84e318d4a048ee502ba3b6c0e180e504e211bc9c484191dce3b8c048803f05321eb2138c15d1db60c4c1388ee1102e585c4ca58b385325242a04d7cd23c23ba4270815d1db6017c0e181d71dae03f40f181dd1dc23b549dd8313011a467c8c291bb02de381c0ae8edb01a243840438ed9051a54aa8f0d4091c0e057476d8d9d31663b7c18391e0b167034407182b50e420da486097aea3c3))))) (q (q (q (ReplayFast.packedGroup 6 0x4940c842a5854a3b7cc4b85f2854b196408d8ee5039a3b6c0658ed30396045c18c831d1dba3b841dc82a5113519661ec85f382363b9427480cb1da6072c8d5808d00ba1ecc41987b122c2073476d8637022e4614881827b3122004c10a8edf08be3b64038928a87b3008c01480c3248d073601781cd07b2625c76f831b05150f660e683d90be60c84193831b1dba3b841ee8ede8be70734c0743d982363b9401784e91dda0ca414541cd805e0734193828307b23b7c2f980cb1da6072c046811b1dca01748d586491dda0ab427482a71c0e218c76c879502ea5eca1ecc02f07b117ce01785f2839b00bc0e685f3b12e17ca0e6c02f039a17ce76f83d9855645320e6c0cb1da618d477086491dda017408d8ee509d2072c8d5808d0f62206c43187cb022e46d42b081cd0ac63bac42d802f07ba3b740c783b705a2557c16c86ad0d025fbc36b811b1dca13a40658ed30396023402e91ab01861dcc1ea91830e0a17bc2fb8ee8831f046c77280cb1da602340e58117235646d42b18eeb00ba1ec440d87ab0f864c541ec818f1dae0fe40d2923a87bb046c77280cb1da602340e58117235646d42b18eeb00ba1ec440d87ab0f864b1c1dc925b034a4c541fc923b1dad07360e583210636336476e8edf1dd2509c1ee417385323b6a0afc7030e0a4a6c7764129807e49ccc42411b89f2006c0948ee930da00c4236856b02e63b7cc4b803108de18d423680cb23564f240af90fd2626046a0b9c1291dd200c4237846d004600a406181cd0226224c2f992110d9904a6018846f0c6a11b40658ed323560cf42b58eeb02e6381c32c815f2792122476f87bd21fa04a48b0879b1db601d4002827a82e7020402481731dad1966018846d0ad63bac06591ab02be1ef487e93c922c212243cd8655079e3b6a32ad8972e7e5dac77141298186073418d81288ca30af403b43cf852e265415ec00504e5057e0658ed3022e15842b593c902bd07360658ed3022e00c40e6831b063a0c6476d8ee11dba11b423785610c6a51c43dd9474839b032c76991ab022e00c4011802901863674074989f01d6043c7038ed702de071c8c2808d1daa04ac09690fa825320ac32c8eec824b1f2440d87eb0f8a46ec10c82bd04e60cc492d40cb819604a4776831f1dbe0ca476d8295064a3b7490a80cb02523bb40928ed506563b841928edd0772073408b82a5854a1f6a094c0cb02523b7c18c831b1dba3b6c1e787db0ca218d4a3a4651879e1f6c06581291dbe0c6c76d83191dba194444d8ee48ca3032c073923e879f049476a80cb02523b7c18e8ee106323b741dc81cd022e0a963e18190825304a4093802f1b3a194476d82a51dca0f3c32a8286879f0a9477286511db6032c0738031050211ba152c117024a3b5406586511db60c9c77083211dba0ee40e69897011a46ac1528e0700b613a490742a5824a3b5406586511db60c9c77083211dba0ee409383cf01a6006c9688ee101023b5c1ff9897065e1f9c76c82a5080e2c0a328c0cb01a6006c3288697851a0a5c91443dba3121eb431a803f07b51946018869709c613a477486511dc91a5e02f9897039a032c0928ed5011a04a409391ab00621ec48b086971dc207340928ed5011a032c073803125263b9431b8a588d2f039c1918edd0432522434b8ee4839b032c07380d3024a3b540948127235600c40118029017a07140e68ed71dc24a9c04093ef064e3bb47038edf1db60a5c34b8ee52a9e622c23d989d1dd23b8cb2a84bf0b851a5e6ce857921f211d2065c0310d2e032c9498ee48ca315e486740cb8ca23bb454680290046030c34b80e901d6032c77091c11db6049476a91ab0c6e13a48848ed7038a29fa8dbd8a3032144260758081278e246e3f6954f1c0d194606180cb1dc2049409481271b3a4424328891b309e1d0248dc0c3024a049c0658ee10ca246dc48d4651a2121a5c0658ee10252049c0188d9d2d921bf431a86511dca478477394c50ee1478654680290046030c34b80e901d6032c77091c11db6049476a91ab09ca29fc0e28ed701024f1c3f694911c0d29fec378a7ea213032c3c18ee0951b1a5c09481270062367454690fb1dc92a3601480c30d2e470476d8a8d1dda624476f989f0ff92a3609381290d2e36748e08edb2832032c77087830dfe1c5c14a8ede92371dfca8d47fd8532381a3e3c4f91dc91a5e34b833d23c11a5e26e91c11db6049476a91ab0d2e071476b84fd09f213bc0408eed1dca3ba470386370fda62ca34bc4f5024a3b5404691ab09ba470476d805f09fa3bb48cf882d01aa006c77384f909de3b947748637240a5e6a065c0cb0f8e44240928ed507a204a4093802f0ffa1a5c76e47fd839a045c48d4697b1764792065d109257a049476a81cd23823b6c02f808d0252049c8d58d9d01961a5c27084df1dca3b9c2bc865115191a5e0188127025244240928ed5039a02348d591c11db6017c95e80cb0052008c06184dd01d21ff43ef83d1005e367477493c72446043476b8edf1c0e0ffc14b83430e064bf477284e51dce1a5c31a91a11dba1a6c8f246978df61bfc34b877d0e814bf66ce865125cd4af60118029018603ac19e80e909e23ba2884c0230052030c884924781d60cf48f080e8a2133bb40928ed5039a470476d805f011a46ac92391090f62467c8b0882d257a15842bc8ee50c6e) (q (ReplayFast.packedGroup 6 0x3b7403c8ad73159049601f84130186062414c953700f23b4c3ca80651052045c065845e823713c4089930f0e2a3674926852a818360ac33a40bd9046140420b84e71052117c31b8edb0c6a5d842b0809106422124a0593ff1dbe61d41468ed9312e3ba4af38ed709fe4f1c4118067018613bcbb1850080db381c06080c7019202f406580c300da045e18f9222819700540158019005a026477384e51dca191ca4240bd80ce62e2036ced71c0e3b7c0658edb00da3b841ff8e0702de030406492af1db2192441390b7314d01b676b8e0701963b6c26e80c300da36743c181170bde02f42df8ee709ca3b9432d8f81051502f6061878300da4eec76a98a30179045e061932d0c924a6a065c0c1018e03248fb40bd8f06031c26e85ef0ac2479c444406d8652221c76d401582363b940928ed5002a1394c424015824a3b540658ed32356045c01180290186005403680bd1dda064427e80e9025a3ba49e39231021a3b5c76f8e0702de5422096c06d017a3bb40c883d9002a032c76991ab022e04b476b81c7076504b608d8ee5025a3b6c3f68029004602f477697251dbe058c0408e072a7e18d40658ed32356017400a806d07b20644941820d839e063e770929b0e1e4aca0b1c0bd1dda04b476d802300520a340b18ed701025c9470382971dbd058e03683d9002a046c77280cb1da6006c4178460817b01b41ec8015024a3b5408d8ee501963b4c00d8023017a3b7c9188ee902c60a340c78ed7105e48b4703418f82c60a340368023024a3b5405e8edf24623ba400a80cb1da604b476d83d92356046c772863719a23b84014808127d2101408787ed1c0e13d41b2836d27ee0a4c773870310623b6442d82e91c4e1b420b1c06d0046049476a80bd1dbe48c4774811b1dca04b476d863707b200540658ed32356063c0e38ed70102246a05ec11b1dca04b476d863700da0f6400a80cb1da646ac01180293122063c0e38ed701024874703988b1dd101b600a81251daa032c76991ab022e16fc773809100da02f4776832b1dc2073c8da40bd80da049476a85bf1dce00540968edb02363b940658ed3235618dc66893fd1dc21a0c1918edc80db00540658ed3022e02f4c4b8edf063e0c640b18eed1dba1edc41f83dc802b04b476d811b1dca0054c4b83d91dbe0c7c18c8eed1dba18dca3a94d907b9005608d8ee501963b4c2b18eeb0ac204b476d81251daa46ac0118029002a071c0e78ed71dc2020436b8e071dda01b490e8ee90fda0a64aa7406d8bf2034c07393fb07ca06641064015802a3b8408d8ee501963b4c2b18eeb0ac246ac08b826b07723bb40c886d72416461200ac11b1dca032c769812d1db601748d5811704d60ee47768191233e1eac8c28799237617cc22c845b002a54ac328988d1db100560968edb01963b4c02e811700360a34137801500da11822f9c0cb1da646ac08b918500ba467c8dd882d025a3b6c08d8ee5220609ec009821508be3b64038988c877309ac0968edb024a3b5408d8ee501963b4c02e91ab004618dc32c919f220620b48dd989104f63b7c00982152462117c76c8ee908fe4a2a135c1251daa0ee41358edf01a604b476d80cb1da601748d5801b233e46ec2f98eed064a3b7434b92148be7046c77291ab0c6e624413c426b825a3b6c08d8ee501963b4c02e91ab063e0c647768edd0c6e023c1359474825b032c769805d235604b4190832706360ca476e8ee11dbe3bb404781cf312e1ecc42283dc88c3021470343dd824a3b5408d8ee50b7e2274773412d824a3b54096812b005e36743dd85f307ba0f6408d8ee5005e1ea4703847f0ca618d423088330f3e0a0c08d8ee508fe032c769828d02ea01ea329c7a91c0e046c772802f0cba0a122f9c3dd024a3b5408d8ee501963b4c8d5802f0be6055c3298eed0f52381c2df8ee71162477431a82848ca7049476a812d025600bc6ce86528be717cc3d48e068f77194c77647a9805e0ab414145f382363b940658ed30ac63bac1ee83d9024a3b548d5802f0cb217cc0e381cf1dae3b843d480d5033248f23d4c56102363b940658ed30ac63bac36b8eed024a3b54096812b004600a40178d9d27d24fecc3a878123660a1236bc4fd0f064fea32cc12507723b522f9c05d0f661ea44198007051618d444243dd87b2049476a811b1dca032c769805d235600c40118029005e030c774921d09de3b5c07481c7021a381c0b785bf1dce024420b87ab0f5220fc01f803d09263b8c76c84b126090ee604898848323049476a802f011e024476e81911dcd0ece0b88b32854b1a6c7e041cd8c6e62440c741918d36068416b418fa64e28dc2314125831e3b8401481cd1dbe049401180c307660a94776818d02363b94018801b0f060ee427284e11dce3ba438a955b03210ee61528eed031e3b843c181cd1dbe0494061989701963b4c0e5808d00ba46ac08b87ab0f8646da0c7c1cd031e3b7a0e6c2a51dda073476d80cb1da6072c8d5802901860c7c95e83b3313e47dc70343b3854a62aa0c8c3f72ca6546a0c7c125312e0a9477681cd1db6032c76981cb011a046c772805d235600bc0c887ab07ba063c41f8edd076e0b5c340869b0765064608d8ee501963b4c01180290186137427080e91dd204349e38e07110e3b5a092c2a51dda073476d80cb1da6072c8d5811706560c947708edd0772) (ReplayFast.packedGroup 6 0xc6cbe74475897e14aa13bc4e922fe5d5c10c8ed915ae3b720ecc0491c0e120429685fd1dd503060f08ee502ba012470380c31dd20cf423f84e103b23b9c902882d1096030476e80972422483476d847504ee1c0c38b85131dda4f4418a86532a520a4c76c447580ca3b4c0248e07240a20cc3cf847f067a11d445883131dc21014a57985c88eb071c0e7847481830ae40ec8ee71dca01247038ee908fe0784061865d1db60aaca8b80c1241a1a944ac8eec8cbb05740248e07240a20c48b08299234107667728ee909c20124703847f067a07840ae80c30132483476d865d03b209dc36b8edc84ef05740248e0706320dac1b682e9051a09dc76c41d983c2030c04c920d1db63b9419e815d0092381c3308eed063e03a401286fb1dba1a6caad82d707c6076477046fb89c20124703847f067a1b5e18698b28d930c649d6465d83c2030c04c920d1db63ba477280491c0e1c5c32e8eec8d2f0c6447e46618092381c32ec3150532194e0248e07067a6222282c0490ff907860ae8ee50a0a039c0248e0703c2194c1b4871d26b60a7c14c8ed91db6098c33094068ca7012470392b305e61b220f0c15d1dca14140248e071b3a194c77481e125a613dc773920510661e7c280803d259a3b620f0c4dd1dca05740248e070ca63ba423f833d29761e1c77694891db6367497281e08ca7039c07080db0186488a28bd2810cfd141607380e101b6012470380c3051a0ac41558ed91db600f427e8eed291645dc3ca850124463ba2280c47f30e505762808edb0a0a3b9431b8eed00f21c5c0ae8ee88a0b18d42828ee90e4213b49f190d91dfe14b49c484d928664a82282c0491c0e145c1588ed9007a0a3431a850509ba13cc27d8ee71dda194c77184190bc211c2329c4ff090a3dcc939841530e61afc3ca8823092914160248e070a2e0ac476c803d0a023b6c14686350186435c771848530e61e548bb952b1dc20c74282447588ea3b822b1d48d1da5145e2808edb0c6a145c2b18eed0c6e3b949c486531dd21c849f190d9261a0d9a329c5171b3a194c18c95188cb361e476b4653867a145c2b18eed0a023b6c31b8ee50c6a4e2477380491c0e3b740808ee30832064a080c68309fe139c01f84851ee61054080985f0c3a4a5a2b1c717063e0db228bc5011db618d428b8717069e3bb431b85631dc9145e2808edb0c6a145c96983691dda039c18e83190c6e3b7477290d71dc619f433c846f271244c492584111dce194c77493e30d6a1362329c4e70092381c19e84852412617a28bc5011db60d1c28b8ee90ca6057477246538c6a158e06184f90a0b01a428280e88a2f18d406180791dda18dc77284ed11261416016846e8a0318d41ec427784ee00f48b34475880a3b5a041c5791da5020616d833e8093020476b81631da601740e380831dd20cf4024828d056a0ab41598edf1db63b640b898b1080254d43ef91bb22c243f43e787fb02b6194c1a180090a0a1ec2024c0491dda11d47729119003e021223ac0811dae058c769817101063ba40408ed70a2e3b9c23a808d30f511d60408ed702c63b4c0418ee9067a195476f98b109c2071c02e919f105a11d44cb8563220e3b6c1478ed888eb020c7748477290e3b8a024c6551dbe012477280831dd2140476d989108e901260408ed702c63b4c0b880488cab042c043408382c63b4c0408ed702e2020a329d897315d194600a80c302cd17ce270847724e1140615680811dae145c77384e12a1e021ca4380850ac63b7c06980d51dc6007400f8831105a0c2c3828477050a216c42592210c6a620a23acee501023b5c2808edb311e18dc76c948b23761fec23a4501855a14043fd882d0ac713840439487010a034c771801d08ee104c142863508bd1406040850088c33b9476d84611db2085427e8eed3116522470391bb01021fec280ced708eb10049d44461b11e62aa1b2c3d9274a13e402d8d9d1dbe0d9423a85791f023b4c9e486550f320a2c19e832706420ca47708edd1dda073c0478b0486cb4e947758489067a00cc208841908423b8c77384df06ca0a34a0596471dba3bb4382985e86cb1064771803f08423b9c9d28eeb091213e419e807724e61c14776832906c90f7614f8ed90c92501a1ecc2ab2a850ee6771803f09120a5c0af927308b90ece76981cf30f90d963cf884d0f2a208c26f90d71dc64f4401f9273082a488424a87032eaa3bb2137c481090e524a135c60b0c65064601e830b312e553c03b8edb0f2a019c8df80c306164ebcaa78edd2ec63b6a092cedd27e63b52060c3290c9251a203cc0791dbe13fc06093c71dae043470384f10e2a049476d88871da6058e00a80c302c9049676f82a11dae100406998970c924ffc37d8681216e5e8a060cedf0e2a13c406181251dd609ac0c880e9012e3b740b18edb0c921bfc37d90e901810646775806300ca01a470393c91dca12044684163852a3bacc4b921522ee06443ca84011dae02040b14191852a0c1cc4b819084d7625c181832b064a0ca47708edd1db60fec14a9215032346ec8bb87fb0f2a0cec16d8ed90f5e058e703818900f6121c2408ee31dca04b620c9118824b1c5427885f70a59046e8ae8e0680f31c542788113023618d43f486490c8e381c76d8ee50a5614b4c318299090206240928ee3097e3b9c272841708be144441991a10f3e))) (q (ReplayFast.packedGroup 6 0x1c77280c1017a3b8403b8edb060e625c879856119a2020a05ec0071dca13b403480491c0e03040068edb052e030c9de8edd271218d419e91a11dc645dc01f8795132a121c40b4077800e3b9403b8ee9017a032c77684e708b901de060800d1db60c1cc4b80491c0e0a5c0b1807707663b840038ee500d2138c26f8eed01fe3b9a065c0c3000e3b9403480bd1dda139c773918d09ba03040068edb060e625c0248e07052e058c03b83b31dc24ef436690f2817b03040068edb060e625c0248e07052e058c03b83b31dc2001c772806901964a9a03bd5771dda001c772856b0c8e4f92003c0150186001c06380bc800f046c03b8ee90092381c0609897001a3b6c183829702ba01e4776949108f63b8c13c87e3103a001c0c7919d1dce13acb1e84750d024b6a0c7c015018615840ab98a4800f003476d80771dd205740248e0701820a5c183827922ee1e543f1881d1066046cc4b80791dda52442408eeb00e6001cc4984631dae158427790e727f61c0c3b986d48237005406180bd817a4ae408d415d8c6e040208dc15d09ca046c773415d80ee3ba4060800d1db60c1cc4b81cd0201046e03b8ee909de0124703811b08f66274c438528823701dc77480c1001a3b6c18380491c0e0a5cc4b954f020301e477640bd8182003476d8049023501de22b80c1001a3b6c18380491c0e0a5cc4b80c33116118423f84e11dda524431a80771dba025c19280e900ca3b4c10688c100b6467c3d691bb057901de0068edb0092381c0608297060e1384c4b847f292218d4c458eed031e003476d8219011e13840248e0701820c1c14b989700b6458c27080491c0e11fc060800d1db60c1c14b80150186073c76982730fc645dc3ca8995000e059c2b092f4801b03040248e0702ba0c0c1948eed017a3ba40808ee500ee18d4150800c80ef012470380c1312e057418183291dda0c8476e83271dc202f477481011dca11fc03b8ed9065e61d4aa04101817a3ba40ae83271dc20c8476e83291dda0c0c07380c1312e0124703976b0c9e3b8c9c4803f090a3b9c20a8100801b0cbc0248e0730ea1c1400681e080ef023c02d803d053a0b6c10b80770f2a1e748df87ff275e477c040833b07a61b0c43140bd82ba0c8476e83271dc20ca477680c1017a3b9432793891dce1a0c0c882a72a81064676e98970092381c76c829d07f6497205ec15d06423b7404783271dc20ca477683030182625c0248e0700b613a405e81911dce58f420d84bf0d025d74227988100ae1ec476c87eb275d06460ae83271dc20c8476e83291dda0304c4b832f0d06064414682a707f65e8a0c8c15d06423b741948eed0d060aa427483271dc2039c0609897065e0124703805b04ee550476c97a3068206441ff870303b23b5a05ec15d06523bb418180c1312e01247038ee3007e11ec19f8ee7017a1e541508076882b625c0248e07051a0a9c03b8ed90f3a0fec16d97be867f01247038ee308f600fc0ae83291dda13a41908edd011e0c9c770830301820a84c4b80491c0e62043d642a982ba0ca477684e90642039c06098970092381c31a864305020aa4773833d1dc600fc209847b04ee4c7a19ec4752df658f2154ceed1dba124434186a515f609de02482a11c0d057603380c10092381c061815d1dd2463477382a91dca0a8413b42a982ba3ba403380c309da03a4016864f25dd09de0ae8ee900ce0304061849109de5d8c0748edd00f23bb4341827700f23bb427780c10092381c296989d03224714483427780f23b74c4b87030e3646b43508ed9054e24320b0c30b0bfa46c41fc83430e061afc29384b109290576060832f0092381c0ae8ee502c218d43248eed30ea0c2c382800d05420786c4b80491c0e140401b8007007e00f44428ee31db220c4318821b0ffe099416c833e801b01247038795105200320b0c15d1dca030419780491c0e030c9ff8ed9007a0a74280879d0ffe62a40b098ab28d105860ae8ee501820cbc9ff8ed90092381c14e803d0a021e743ff98a91dda625c0b0870305520206182808082bb193c8bc828a81833b7c060815d1db6193c1ec415d8092381c14c81e11dd23b7c060806902ba012470380c304ee3b6420a8edd234245dc3ca8417067a3b9c04c80e9063e0c747768ee109c61e3a19ec2771db2105476e8edf02ba46848bb8795082e0cf40f08ee9018201a40248e070186124426f878f1dc20c74074890b0c82191c3528eed0d06243220bcedf09f2030220ac33d03c23ba476f80c100d2012470380c324221b24a9484f30e063b8c773803f090a49ca13bc1e11dd23b7c060806902ba012470380c304ed0cf60f08ee91dbe0304034815d0092381c061828d05620aac76c8edb04ef09dc3ca9177317e522c76e8eed09f6484213bc0491c0e00f419e8015018661cc8f8848902ea158c77541e19dbe030c06084ed04ee078476d427785560c6c327946883c3030427680791dda030c03492111dba4f8c258815d256613042658ee71dc6139c3418415092a21048dd9474818305740248e071b3a3b940f080c100f21c8477685131db60c542958653082e19748f483691db20a3401e821504ee09d40ec91771dae1e54528465d896213a40248e0706323b7495984c109963b9c771868308f61254909845e882f105c20994ab1dcd194e860852a8a27078406180670556) (q (ReplayFast.packedGroup 6 0x5bc0378edf000e03ac06980c32f661e543ce91bf0ffe01dc76e919100963b8203bc001001e3b9432790b6801301bc76f80010092381c004987680df000406381631da6001c07580491c0e044c774806db172003c77280491c0e138c776865b06c9003e0b18ed3000e012427084e91dd24f1c005c06d1dd9002610d800701a60a3414294830c92626477240018012000476d800b001b0a340b18ed3000e03ac06980491c0e0a0c144914f1db20a7476f8113021e193c7748ed71dca0564417400b82c63b4c0248e0702ea058c769800f02ba001c007806f0f2a46fc0b18ed303963b5400480011db600340058edf01d6034c0248e07002a030c03b8edd00963b64153914e80ef4fcc0ff93a08097085c930400f8012000476d800d000e03ac0248e0700b6020c8ac400d9b3a023c0468edd1daa088c1e2939f2652557a000c50500023b6410a92e900023b640248e07007a14140b18ed3000e03ac0ba80728003012470381631da605d400481631da6001c07580491c0e00341fc80010f2a1e6c00787cf1dae071c8698ef28003141400380eb0092381c039806f0002012a007d1770f6a058c76980070092381c00a81ff25e245ec092400d801a3b7c282800902c63b4c00380491c0e003c02581c71dae4f1c037879522ee01dc772988b24d63bb203bc00702c63b4c0e38ed7278e072c76a85050012035406780cd0092381c00a8d9d0b7a01dc03c8ee302521c14c3f815e80f3015c20c80350426088413a85770c6a49e203bc00702c63b4c0e38ed7278e01241388e0680df001c0b18ed3038e3b5c9e380eb0092381cb9f807b1dc61fb42448ee5251a3baa025c00d1dbe14140b18ed3000e03ac06a80491c0e016c431919f22b253cc3ca91bb000a158403d827508b218d40bb400f811e0234c4a400d82c63b4c00380eb0092381c0878ed7038e47da005c1631da6001c0878ed7038e044c77480eb01aa0124703805b10c645643ca8003007e01ec5998ee308fe15849548ee48013058c769800701d603540248e0700b63b840e7800d1dbe044c0878ee91dae05bc0048edb25d6002c76c400982c63b4c0248e07000e003476f810f1dae05bc77080eb22023b6401e800f115a01cc0049538801f012470391011db200f400383d902c63b4c0878ed702de044c77481cf01d6016c146914d2c92089476e864d061e1e645ab400d8092381c006829d052e01dc76c821b1db5003600380eb0092381c02d81631da63b840e7804b233e46ec8c588630f961e5406a80751dc601e476d94b722060f3c139800d0c6a01bc007850128e23b942b0927880f301247038079010700f476c821b000e034c153828280f3058c7698ee1039e0124703805b000e03ac025919880eb0124703803f00e9012e77081631da6001c06780491c0e005404780910002002476e8ee700963b6410e97711dc601dc03a87950f6a05d49834077800e034c0248e07051a0a5c1418eda80eb001c07580491c0e005406180bd00e64f1c32c404b9dc2012470381631da605d40248e070012058c76981cf000e03ac0ad91692f6500360b18ed3039e001c07580491c0e016c00a80c31dd24f1c0898ed71dbe466c1ff93151daa5d7c779400b8016218c8cf91850f2a46ec001800f2e7e01d413d8ee308fe18d486b8ee48017001c0898ee902c63b4c07580491c0e023c0048edd02b654a487e8ee30f365cfa003c0071dca13e40038ee50092381c0068edb0016012c76981cf1dc2030c03493bd1dba01dc3ca917725e1012e025865080ef012c03c8ee9000e3b940248e070182003476d8297017a4912025c0791dd2001c77280690092381c060800d1db60a5cc4b80c300ee3b849de8edd010618d48d091770f2a012c2b98eeb03124a1a025c0491c0e03040068edb052e01e477480c3000e3b9403480771dc24ef476e80830c6a46848bb8795017a3b8c0058ed303963b5404a85750ad603a40258880810701dc77080791dd2001c77280491c0e03040068edb0ad63bac86b83b880ef002c0038ee5039e020a005c0791dd201dc060800d1db60c1c0248e07052e625c0658ee3007e121405e87ad0f2a002c8bb82728197001c772841901963b7404b80791dd2001c77280690182030c07f846f277a03a42368ee1064a145207fc0070f8d032e03c8ee900ee001c77280c1001a3b6c18380491c0e0a5cc4b805b0186023c10c94f12802467c31a87eb10b61e6405e8ee308324e24973846f1dce3bb407386830e0a456c16086d307f20f5493b8ee0817b00fc242987280f301e40038ee509da01a40248e070182003476d8297018603fc06593bd1dba02f48de8840817b001c77284ed023618d42378411017a3b9c77680c300d203fc06593bd1dba1a0c03b8d9d092a12c4947852a82bb071c76b411b817a3b9c77680071dca13b4061806901fe032c9de8edd0d06003476d807701820c1c0248e07052e46843ed87e3107e207436887030a5612c424b40ff817a3b9c04880ff0182003476d8307312e02f477380910092381c02d80770f66211477693250fee001c77284ed052e0f6c061863521b211bc77f826f1dc61044775803f0ae64564769816f02c23b5a07fc0770182003476d83070092381c14b98972205032e77084ed0186073c0e48ed31dae4a8c2bc90e70bf61b842f740bd800e3b949c48635001a) (ReplayFast.packedGroup 6 0x18443d647cf82221f3a40dd24d1035284e18393b693cf139c9df49b5b06a60da4cac7473089262e25197a692b303c4bde491ba6e65af2486c1d725c51b7635386dc898f187426345898c3a1622485c4e51fcd20be397882e8e33044c38c49078f065f9247ec6b12fc523061ac9792915b1a9cbad48a380ce5d8a44dc6b32dc90c5e0dc831691231a9cbf048898a6a5faa266c1070999221e29e9710910b44fcaf848818d4e5a02431c75b2ad5216e07d931490b3006c93447c194261f02426d5672b01212e20c84230ab921260299138908b071c0b881f4906718c415886792b6219fa418c3250d364cda3d8c3150f6105860b08ba1090211f423c8ec082c30584418848709063b12418d09509123af20b0c161212d20be39a873d057920ae1938288904f209c0f581ef150d209e4c589e6903f14dcb2f481dad7242d240dd0c10159205e1ae95f8902b5184219966490031b1c88847fd9072217a3f7d0e509de03442f7416383ae058a3f6c42d2cc91fa62d6855a8fc7180430f47dfa72a4d5a385c6b9228d14be3bb852f0e151f4e35c92808f4b063c22741578fa61e920aac15702aa45c23e7c4f100151f2e3ad91348acb1d54298856510b256623e4c6030c7105860b090a48f8f14dcafe92848f8b1b5c85b83c68f87112cc0884508f7f143485547bd8c4250ac37d47bb8f7635ec3658d808f771b043638d788f6f35fc6c286bf1b051c6627887188f671d8c2bd47b189d218dc8c347af8bce17a407447ad8dd24c5c35286ad218d1eae25397fd0a8a052c02a804d28b11ea630195872ef253d23cfc6c114ba518a3c7c6a30d3a0c9437f415b8d8e056a3c6c58d1145165e2cb8a21194e28542c78d048f0f155c26e477b80aa60e225fc4bf1dde3bc2395c10f041d1c9e2bd811d2a911c6e167822c8df70dcc1c546e58336583a370c2b70daf0c9c14546d383b60fd2368c62d0cf11b365d6838e8d930f8c289426b8d5209aa361c23b10ce2004b0c86208cc301dc39d935e8cbb195c952465b955632bc2198ce28cb322443bd465198c21714633464d9a6617146ae41f383360fda0f8c1c703e505be0b781c703e117b62b797a48af3180c3ab872a8aef14dc25397fd0ab901b630580770d6a09aca2c821d009e0bb403645758bda1b922b1c6492f1914563ab885510e21c9a289c40b08121416b92878489e701a4b4b44eb9d8212dc75f44159dea3eb21ffc3ff082a2c6226ec0552b4a114225fc09b1dde3e0c1708f90897327041d18bcc892f00e402080431cfd11d697b846c88c70074017814a88c30c9c964445d81a6577220bc1c70f19105658783ff08622c42201c141027654821ffd531161d02e608180b887bb1b045d443db88f60f3a1ecc1bd009a06ea1e9c053009e06fa1e7d31d2ec10ee602d8297060e45621d9c2bb2cd50d96091959c86b7163422c95e322810d06343881507750cfe91396c9078d0cf6359914686770d6c12e80c8864312e476543178206013405a430f86f605a215ed2f708e10aa63a496790e810a8e32f86bd217d0a165df8bd284f71aaca684279ac0e189a13bc03305a20b541928a4884e3186403b426f8d66619a10cc02f00360992109c9b50c41083636d878483c31b7c95d41d9888a15720e7c3a71391073635c830083230cd4201881f0e11063e018801f029105de04c84f527cd05ce0b98f4102fe39520b9c16d02ea38ea0b1d0ff0bdd05865d084851d8d057e308860b0ce9057635986b90a55056e301944882b31a9c9ac97bb0d3904a608990e4824b5f1c739411b8a6e1d349ba855d0afa0406216982c81ff0dec09d936e81971afc38340c98d6e18ca063c7390e6e05142ae8393018b10b4b9740c38b6e156a060d625171502f61a8840e814f078c2f740838d5a0b2c351407b806a1864167807680f3051cafe936c80ef129c96e407584b6051c1c9406f83d20cd47ef8fe50d063f5a036c0b301a6041c88a82d280972ad42e68d1880931aac35c80ac802b041c05940118d72589a007c6bf0c0e1fba006cf4302f20624a99400b86564fb2004c6b909b5001e37b86ff09ee1a8a001c6ab262d000602480030002001c0048edf022a0c2c080400980163b6c00081631da6001c0048edd21e261c2004c00f1dc2002c76d800902c63b4c0248e0700063b5c0b7800701d60054111800d1daa47f401b803d1db20a8c1749768801f001c0898ee900163b6c00481631da6012470380031dae05bc00080c9018a03ac18b87bf1dda01cc3ca801129a900369f980a7273d002e0018001002a0c4c1868ee11dba002c76a81c127e5002e0b18ed300020c3476e8007060e3b7c00480491c0e000c76b816f01d647f401f803d1dc654a476c40098092381c0b980010092381c0048ee106120c5c76f83dd1dd9002600080c90019000e0008007021e3b7c1828edd06163bb418398bd1db500060b18ed3000e03ac0248e070002031c004800300da4f1a004c06f1dbe0124703829700123b6a001c001009201bc003811500163b9c76b800f1dca058c7698e0700963b6c00187950f6a45dc87993890ac218d4c3588888017058c769804909ce002a001ced700963b6c0b18ed30092381c0b7806f000e045476f8001001e3b94075807300ea000c77190d92a3e18d42b0931321fa2222025c001001e3b9400380d3256a058c76980491c0e)))) (q (q (ReplayFast.packedGroup 6 0x3ed24b0d061120523ee2e688fa8aab1554490896112ea468c4b685b892eb15544b0897512f7037406785fd041125d6207892092c325d44b0892123465d424bac9610046005c4ba814926e925d64b0801700460544032806312f525862aa892100ca018c4b091a3081e17f44ba891712f7003446b85cd118525d62aa89611242103c2fe87490ee253bc9c2496da876451a4b0c55528764d6a4a7c25d06012426355935a918f0fdc203457ba8c6535c4ba4555a0c215ec4638555128a50a4481974d1202019c031935b26ce0adc11787b28aab41844818555128923b6034806500c653fcab68fe51f6515562bd88c71242019c0318023002e15542be85ff040605249ad82b70c5e23b4480c9010b4a163446c490191a216444a748eda4ca4bb4a6686748f6724a4775893904f2431421989410d5624b22aac8c711da08bc2bd892100d201940318023002e468c0a4840f26b609642fc892902c210b42aa94cd0cea1ecc7758279127123b60338063056d231e2bd906100ce018c48488ed12c214d44b688c7056e009c00b80250aba5ee4318870b089d231e48083a1118d25b6481897b072a009c00b8259089e25b4494497b9242037406796cf11fd25b60328063119a05cc83a94bc92c324242bd85b72ea22576774839091db24242bd895d126a019403188ed02e61434283897b10d22582484c9450af65d3449080dd019e24224b2c8cd297a526a484c14511ff0824207457ba0c201a4033806311fe15ec48b89350b5e53040b08fc3056e242248bc9210046005c48b457b91fe248401180170af6245e8d1814a8af724a447f891700d2019403185b902c23f0c1c7873f0af5245e0118017029d23fe47f906100d2019c03280630b72003446388d1056e3f0c0b048ff91fe0194031896d11a200344b2974b122d25b6830806900ce019403190f902c200344b688c6a1f324848d1896511ea3da4878d4e91edf538c3b8496d9f860ada4b2c92100d201941c8840f0e7e1ce490f85b491ff24844b2896d234623fa7b4c06900c63da47b78f6b08f638ea806d00d00ce018c81b82991d553e467c88392a1a705147c89348a16b05147749348a163005c01282611de20992828c92101be033c00b802520a24d6a851d3970815414620782f320a20da24b1c0df019e005c3b882f306d24d949804261802e00944b18260a0eb1ac49ad4963802e009498c8962a0c325141d488cca0a34d94132500d80ce018c7a0c2a11e813fe623d8ff89fcf19cc00b80253062099243ec2bb10f93b2622c86bf1d913f962428e509fbf4d4c4904fd79242033c00b971329d64b027d6c20302913eae0a2855c9f2f1afcb4c4f918e7e15727c1c1450abd073605881cc9ee717e4a4c493d86ee5b72490c921127a3dca47fc5cd11fd3e062c784591d8e05d47da4f73928a0e9c4664ebd8a621d5c3018435136d252630184590c3e4e44a7a493d92523e044a4892101c2037c03488cd297e19cc338866b0dfe250c7b9893d28661b1c499858f08b23af42d690a69f0343a4a6186730ce219ac494893d119a3dcca1985ad1266116475e4f73919a24a407080dd019e14b4a5e820f29353af6494893900d201940318027002e114449784351d7a05d47d54f558b5a5d427a1c93928c625027a0c2951d253c6e75294ed1d593c5614a8e7a9e0719fc77bc7cb0cf106c60d88e089deb01940318e4f9ef6393c779c1711cd93bc6359935a853b0a7474a4eef8e7e151416783cc9ddb0f8cb2d86c89dd71d444994ee98e7e156a412c2a7302d17ce34e86a3064a5f0a2bac323146d06ae2ba97232615069e0d381ab03523d520d3c001034e3c4a21dc4e322b5104e084840e86171fd4b804043897a010c23b84130be6209421d4305860a41d41889050860b0c1418590608117022c0488f0287e7035c9b983f2942b1d4450a408f811e022c0488f1a9dcf0ff42008f969dcb1d042a2c5450a8600d2771cc3915ee0e945eb4ee1949629841d28a74882b3bd420a8ef7097a3eda76fcfa91f423e4c44e8fa29dbb138427184df21453b6e36090929db3561407387ba9daf075c2ff4ed595ae1e3a041c08309ee4652769c5c70b9e29aa292c5250e453b2e2db94728fa31f4472d81c71c810b26356861905921a7a762c5f70a4d3afe0ba816d1c6539ce79e817f1c99389e12883949c0f47fc0e04cef976a355a55acab5154a17246774d9d812e55326c2c1db078652b26c1c47f2a7d3606076954e9aff403478a82dd202d35ee1f183c69af34504999966a9ac3173c2e58a909a3357042e695e89a0b185c25686a48d271cec34985c299b300ec07a817b00e533463a0839102464ed23ddc1130a59162e2b090b31986162c4ff47b78f761eda65cc90b24265d82633c4092e5a103a5dfc73f0a7214ecb469348975b0cc411b8212974342cc5148cb90b4234ea5abc4d72a2a134a599c60328c12c462538002961f028c8c99180960b1ba498b4b038326537256bc6ed262d2a06af28a5a94bf297c5408a60958303b4a0d4ab58b8e173c5614a8187aa29da53eca7d0b9a17145404aab9aa63564af68d60951b0aacaaf82f8950f0d141a994b0904f209c6448ac103d228c253fca3313d207b44c64a79930629e40f78a928af71ce42bd4a5da96630ea52cc10d056d28de39c87330e7e0612510c127216128563a68c248f5b) (q (ReplayFast.packedGroup 6 0x5cc24bac0172ae5221e00b888692e7005cb744971802e5be24b7c0172d0525b600b8c7e92d7005cac94969802e59e24b2c0172c710f2e00b83ca8dcf005c3734963802e574a4b0c0172d19257e00b965292b7005ca914957802e48aa4aac01728bd254600b9210929b005c9f44945802e4ef24a1c01727a5250600b93ee8693005c1a44939802e4c8a49ac017269524ce00b927a925f005c953492d802e4b0a494c0172249248600b90ca922f005c86640e9802e03a201ac0170069244e00b90ba921f0ddc78f4903887227ba480d0c1249a131a47dc5d5126123de2e48ca691eb43cc32f48f18b9a172c54748ed8e924e2a474c5cd0b8a2a4a473c5cd14c5238e11d87bc91bf153436147298e5231da46dc5d511ad2366a25840c91af2f942e28be891ab0a8474648ad973a0e844f8420d8e721cf41bc820d223622b236ec6b10dba1dc2468cb83119b0e844e046dd802e3efc36d86b10e5a1cbcc2b820d115a1b7439181e306464802465c2d71f820c8c3c248c98c225c6a45fc6ab16090c2e185942291530f4499848338d7202c417f47938f225d1c3844729874e27f2185c30b10dd1a1e00b851307ce5ca4b9e95f88caf5a846534653a39e31ca2c5c0172e520d74633457b8e8a493203dc43d088a01ea2bcc7472715143e00b935f0342129c35383c50cba1a84953852309d7029426b442f885e0f149af442f8d56129c03b86a10c224a6a1c3d785028a3dca03dc017089e4d7c0d0807a85cf005c32b42618f3221020d8c017225503862c58ba081bf1ca434340dd83a206cc10340cf887a1562034c21d2fb9019e00b81412cf90196a7d876880b32f345f983a71381009659683a115c5008e2758e18802f00944908059004643dc06e83950af61b342d68917002e4afc9ab80638baa4e5a011c57b00b250cc2bd892100b21d0c06f80cf0046005c03185ad00ce17dc2fc814f295e232c46c90f111ae3da429888f507120e1c94091a31fae5c4c197809b05ea02dc1b488c90d6a19ac17388df11c61fd42bc4063919a15ec490806500c6008c00b800d1f5a0492033c57b00b216b445440278a1a05ca012c02512660164a199496804b24840708059004a09849ad91350e6e1564318842d0eb61d2c39a90e9045e01a40338027002e113ca669783296a20cc20483d103623d0c43290bd10e21de44bb897d0f6625e20d8c92112be25540d8895a84c3009402c85ad292d0386012892100b2008c00b97511eaa44d42878737040605242ad402584c215ec012842f129a1e4c490402580b20094b188fe6804b098402c8fc3117e1d0c07080cf002e009446882650ca6240c21788ed124201643a18023002e080c0a5935b12c63da435c900d02da23a428488d491a30164461c62f250122fe49080df01ba0ac4204891726d615562ea83f684c315842aa805900d201940318023002e5d440a788a9117e23d4130875b0a1e230c00694a71ee1230e02c87430bfa3dbc7b448bf80b2248400b92810406468c9e194a52735098602c8fc3226a005c011814f0e860384067802511ea3da44bd82611fbe19c432982689153005c011814f2ea22484468894d295e1e4e10188fa8d8b11ec823457ba92e01622aac5550afa254402c45558afa248402c87430046005c89a87370e72143c10185550722052c2ac86310af642c4871457b9242155402c857d0046143c1018017226a1ce41c8814b0e6e1564318842d0eb61d2c8749377045e009c33982b1089e1024bc183d10d8a1e4c3bc88b71172219c43a857b12e225544b9896f12d21ece3038b9e8f2701642be90e926ee257c2c7896a8d8b248447188f111be51344744555924215f4287820300b244d439b937700ca018c011801702921fa400688d711b21604468450f924210bc8ab949e885f248420782b120a105560b88e5880b3248402c80cf02aa1d1c21782030ee25d3c0a296cf1c0e0e52281d39b038110be466855501c224844b0835f0f7605544a2805900ca018c49483a1122652f40a2817282ab1554490896106be0384034806500c605543dd85b9085e0034a73877129c60584494442f82aa16e44a2859d0aaa0384490896106be1eec034806311a2236c0b08e051edd055646680591242080c2aa896106be008c00b94af29ce053c3b894e31dea03840678929125e055421a852b294224e20aacef500d2018ca4d88ed08ee1214c194059919a258449080590aaa0d7c070806500c6008c00b8155029610bc09285a70f762594494442f80b2008c00b974f12c224840aa814b0a6a15541af80dd019e01a40328209243e1ce43b1823187e219d20d8d44d12ad0556067806500c6003491e94ae80b301640328017004605240aa94af00c60034067923c82ab251402c974b119501662aa896100b20ac41ca4059928a0164461890102a9062e18a8d8082ab1554490896106be23a419785c9126a173c46a890911ce341c2ea88f080b325147758023002e052c4b08921019e15541a880b306be0cbc47b89331286164402c806500c6062c0c181b080b34d6c49985910aaa24844b0835f12860d4448788bf1dd60cbc02c89290ed2228445388670f221c3438485090a1e140c4968909294225047a189390f661b142178437046205520c5c13112521da44b688a90f26062a4b6c06900ca1da445387910e1a13fc23f88ed0aae) (ReplayFast.packedGroup 6 0x44ce8959550a24f04fc65348899112449a895d7e90ab5449e22792eca24b49049a9511983c603a2882c13f006943c62da87dea1bb171468f4b9f89fa2e7a66ec5c70b8a3372468d36b06ee0e3c12482572e561d241b288d118fe100c308813f21f132562e9910491a30d94b0048b391662342531c7df26ae15f4b6948b397e22a4487b822f17d622cc3a68a6317de1814a11962f10ca0f4443c933b05725f9a54bca970b9a32b2531cc9514c6242486e4c95952201649b5814517ca387487885c517d21d249268c94a21314fc63f5105a6e60ddc1c7910d033e25d4881c20521fb0d7420750fb913e42f4450887b07ba5ab49c750f986ee0e3c12b910d26d6358608f814a91e323c46b04c958406468c1ae819b28b5195e32b8c94a1e32a44468972b1c3932c664e85cf152d2a665df855a9523031c5f948f799622a62474c8e90b9a23da474c8e9152143364c185cd13e104060ea91510411031e08080c714c643342e7886917c543762e78be2a19b17345f24fc38b4e4bb2473c51f0bfd040606380591f861d1c9c58bef027a2ee44738beb17ea1d3446881012d9d3f0e09e805911ae2ee68d193571623078c9cb48e797d2168e2d189c0915b12b434e40c7818e2fca3b0c28107ed031e46880c7177204f45f589c1115a1d842d185d117d122b65f88bf514c6517445085cf26b621ec5f186b90d562d0c5f7865385760f72063c65317d6610c0a28747027a2fd4456945d00b2228443380c716220f44473935717d2171c29b811b17c63f0c5f748e78ca605144734b11a7b22fd2456c145115a2702473ce271c3922b62be93630ec1194e5f98653115a239c32988ad116604f45f88b110b0616542e88be69623172c2e28be916220f449ab9050962355a4ac7914b0d7a2c42459c13d17e9194e5f986530e53239c5f246538ca6433402c4653827a194c5f88bf517ca1d242e585c517d22f8c10188b3249a2fba329c13d20a21ca45fa95692296563c35e8b110b96194a588cbef17da2c445f147938d821e4a866c57d0b2a1f7e10194210fbd32c62e68cb0a1971bac37680e8a0a341445e650b1807a105a828d69d17e908a611482d49fcf4bdc87d4fad9ee62f3246dc363226504f609e85d511b62fa44348fac9f23015c4894f698b6e4dd23b0cbf30b222f9a09ec13d0ec13d1e1ae834b01d123364668bf28ec317543b0458b8ebe162a70ec9c107522bb264bd7d90f092a4e29a8c7e951f154c09f8ca70e811dbe2e489f48ec3298c2e48be88d0f1a1c2e785c9192d1a1e54985c7151d13162ae8f910a7614e412d824d006911161a2835386a603a2154c73f0e7a5b6c0ec82a8828703540728206827b111409e88db02861314b27450580a24e6a262c7470406206c7f34143888a04f41f1965b1b0204f4222964f088a04f410187610b6d04f626290e9098a111446d813d0b5a050c2ab85050d0e06f42df84d50252103a343c8db0286154c0db813d0e8e1dc426485c28a0b050c262844511b604f43a387590aae1dc40ff876f21ce507c26a84f51dc9050e09e88db0e8e1dc40a18f69038112ce20285048287111482884c4827b131487488db088a131485884b31e8e050c09e87590e8e1dc42a98e1d037a102c1f285bf0f06179c34386bb2f863efe17386a49c3b236c85884b3028611143a396610ee112ce26290e9088a080c29384c50eb2236c3b690b12aae1ee418b81ff0aae507c7df8ee509ea2f8c20ac41502ea008e01194e5096612f470e50b1898a111446d8537216142ee1ce8b82a1631d1c3b8855d20a207040289660a0a358ec0ff87591733179c77244c591b614dc86e85e311b61d1c2228b9920a2050c2628f47027a1754b2f843d006a089c2f3846d08161e0c33a8ca72b2913162f184c4a0c360ec4bd44c591b61d1c2228b9920a24c0c2ea87712cbe13142e150518e8e1dc482882032e263da60dd84d10b7a15725ccd0dd0bc6236c29b8f690baa16dc5cc50519eaa4dd2806cf552f09162e2ef858a9fcf51cca0e4fe5894e50727efc43d006911162228bcc9f874d3c7e14fd785761afcb35959b2d313f0e9af84a70d56066417385f29f7f27d42e389ee888b11147b9cb83073227025ccc7470ab615640a18b0baf3a113a222cb9911b61d1c0a287711ee62c2c2de844517d23eb62e38be29ee705142d687e9216a157c29c8057089e13442de81be9edf13fc26b48bf894e22fa5cccb991ed3236c0a285d507221cfc2ad8f558bc616da7a1c05726013bd6b7591049ddf051463c4eeda4aa607a775c1db2cc511160a2855d30865b6c222896907213ba62318392835717ac0d547618ec238125d6c603013a2eb26b0cd611929005e00b8eee9b3b005c6ce4ee5802e5ca2703c0171dc9151600b85449c0b005c7764849802e21225dfc017177d141600b850499a3005c6684a87802e2a1a6c0c0172d791f3e00b87ce8fbf005c3ef47af802e1eba289c0170a251b2600b86c8869b005c1a6465d802e197219dc017067505de00b817686cb005c1b24ca7802e548263fc0172dbd100e00b84028553005c1544c77802e449a0f0c01703c106ae00b81aa98e7005c8c64c67802e4ed25d3c0172ee1045e00b81168017005c0054ba1802e61925cfc017174d2e7600b965c9237005c48d4ae3802e544a4bec0172e7925ee00b972292f3005cb964977802e))) (q (ReplayFast.packedGroup 6 0x29c2531c8a70f221b0487d8bd72d322d2a515cc952951289e1bb93730ece15f43e0858d0b4a28ac5118a270c0a1b04bbf8a0524ee0e3c1c885592256092409f8fde866f1d9c459828d254e29f42da8ad3066e298c62c8c10866f4a9c19b4ad3942a52a43ef8ad3182e5fb461d4a7da54e0a345b283371e9649dc5318c5914e2173c600898b250e29f41c84c59aeee55a25b2ca15254e52a47a59277189230ecc1690c5085a10cc11796cf180e4a2c1c74aaf93161aea3f3c8dd0ece22cc0e790b30b6e1f9c05690f9039e1d9c45988dd216616dc3f380ad06ee4dcc50a87691142219c93b838f072215641178249085a4414313843d153d29f609f81b08fcf28543b488a110f6219c3f38a7d23ae4a9468383dd28ca431416d8b4494fb28543b488a110ce29f45479465182d2a3eb658d5a94fb348c2e28d4c8fcf0a343f383371e9649dc2ac912b0ab6051409f97ff08362aba19bc33726991f9e50a8c3b189260b42169384866f5174450887b0e9a55a43608d0714ba2cfc5d48337218a0cd415d87e691bb174446e4a578e9213cc63f48dd8ec61d9c46e85b914ae29f47a5921294fb295c46e87670b721d8c94b4a57953a237646e895ba6e6234246ec1cf0ece22cc46e85350ec6256cc2181452d9e488c1c883952db610b4309846906e208bcb4f818d104a0a9c35e82a319f62d9462c82790e4a4b5cb0d495ba83e1d8c4ad873d06f20dec8ce92a109462ada4adc763071e2a3c4ca82492271237629a87630afa23742d297f326c644ac09f8727194e13cc89f46c9acb2488a0e7c5e3039e1d7c7a587670b1616dc9ad86bb12b61b24508c5e7102e3b92364c6c9027a262c2f38ee508da0d742078111021205842288257201d256e8939277019e4a1a0e7c5e32546175405681cf0ea24ad450841cfa16602b409e8769114e1e444ad8a7d039e17242e2850d2172295a4adc7670b6e0ddc9b987490a6e01e49ba9385027e256a95ac5c914d14ace39f96db250d2b2e5658d46a547178c2ea92a2a55f13440e052a78b1a16944e352a3827a1d9c2db92a323ae4a9495385c52af94aa619a8b44a54f2844bf68c0aa54b30342e28c26a5474a8c54cd843028a2a62951c749283e14dc9ba93852ffe44ac09f895b083625a2950d10512c20e5294bd6592427488c018846924254a4e234920ea51b29542e48b48a517262c943c379220a07644b4528398561724538527b8b3e16944e44ad39a6217345695279968a173452a51278ebe49dc3a4838f07221d0412b9126a4ef1cfc29d92738a7206c2547c749071e0e4412b8a8ea4e30e9c934c9810b922722687d30b0bd625ea13fc2031a1e5c4a116c27f04592b2e2e48acaa423483c1c7839104ae4842932c24f1dd147760a290d30aba097c8ee52618d764d6a8b3d16706df0bc41b74ce3994e44fa558c1692f1e14ec2ad4aaf92d206c2116c2c704592a86557984715412a8e6718aa31561338e2e685cf19c12a965528ce295872ff42e78a6c95672b0c55985c91a2d2b0e2e285cd158549763608d68a4b7495439f8f1ea4ab067c2e15247a79e310a922c60725ad48062f59200a47f593cc008b3583ae2cd2900c1ab01a207fc4b14aada4022ab24bcc5130bbe0f9c4bc8962a3cb1d3c8f24aadaba22ab2557d847155d36166c281db02a7054c1c84b6596ca171c5bc4c5998d2171c62c523b93aa48c61d3922b97a2172c5e75229ad1e5a545fd5223a3e2095c1248066a44309fca47521f83c6102a90ec031242714fcaa4521186ca1c9a907c73f06f655228f8c38f072a05044b4519b81a6034406a81ff07ee31da033c96900ce0e42673c39b17a52ade8f885c923352aa66738ab70b962aa2673c5cd0b9e339a906d5bf0b9a5732905d189074e48164e285cd1301462653085cd17a12a768c48a9d181529362e485c7149948062e695cea3ff0e9c53051fda8ce270a369c37721ee47f4369910ca3fb0ddc87b9337078d47de1c783910432609a774c3791dd147c653285c714d5479eae58bf70b9e299a5e1c2bb178547963a88c1ca2b7456c17d51e18b9a29ba8efc10305f947761278912a39f51ac5ee51c5980647062e78a72a37f16942cf8a32a37b0fc48dbc44106f244128c5d18b17252a4e3a38a92a36b559c57551b383ba17ba8d6ca4b0b9e2bba8d5c969234344141c8519f95be0e844c9519d8a6a170c89f85e52959466e2e78bfaa3332bd42e48a4a911350a444484690e4d464e53691918b92309a671cce30b9e2aca2a0c54112414636b8e83f6a3170e844e84aa58b9a172c5524a81950229828c4c5cd2bad06762a2819d0b85461e2188cf6a30b2f5c1d389caa307347c2e28d48a2ff30342e68a6ca2f304840a551718156135a8b4c97d2b21459e02780530381344e06a80b299d70d448d14cdf99be33ac2e58d12a2c7458c68b85c719c5458e2e29690995f1714657492d881624b42ff494f8d6e253a307c60d0c1e44128b0c0d106d145764cb8415161926264c481e903da28ba8add5c305f92c0e3068b02a2b3148c28d80e893574bbc26a409d930e282404e89aa9543172c5504cdf8b8a171c66f4625ab2e18928abc03322a3007c132514b89ea26ee29b97fc933f244c3a0454b81a25ac2012c7670a960ea4012899e8a97152c4dd513f8e8e14dc3a04957a256255a89cc73b0c26156c882c1472209) (q (ReplayFast.packedGroup 6 0x1b0477c435b8c0e0d6a22aca890f662a12224c37108a901d6a23825d00ea4dbcb7e844912d1471621f8968a3431ad4a6d45999dde0e421d3c5372d450e1e1c383a7234227142cc89c0a37f173c4c051a1874e26fc1c3857d237e46842e89270a37f0e9cb068386a3435e14a0743a7870e16941d38bcca29702b462d4a05888211248a5458d940a16344f74985930a16344c15185a5660e428b9ca1b1af103160629334870f0e1c8b99567137d45ce1c39567070e0ea4575514b92d20e3a89cc6091329449e23490fb8b72552250dd6cf308611044b7498d943617344c650b7810e47248e196c0a0c349941bb90f726d6583c12f8d60a01f453cb24933a9f57533c4b980109af34cd40a28f432d9d0e1e1c3934c9aef199412a86b7025d1a2e53085cf179d0e1e34585d1070d1a2e345927117aa33862e48a608d170e1c2e8868a9967172c4e1468b8d163144abe83a70b8a2722628cbd50b8a2f42345d40f039e1a2c216838712ca178c8c2967130592f0e67085c71a292d6628680ca9697314415d8b58930f0aec6bc48898ec614d42d3888890ab143467444b5a8a612d40654387a69a261ca0781cf23ca1da445388770f2221541c39365178635dc8e783a70f6627321c3c987281e073c1c38b4b2af92156a0781cf23ca1da444f8855114e21dc4508867070e3eac7cb8cb32afa519460d913d186532ce65987289f574794459900f2fda55f27cbc25106ab1acc1aa812e9aef2fb45a18f9717e132ce063858917d5321609e8cb29787308460e8f97168d2d2e1d39739138e27341b8853129bd24f649e8c5e930f59441c387691142219cb28940f039e2f445e98bd90a62181c44c8371071e08bc12c939317ad1a2e2ba8faa870f1d9c02c940f1aee261c8f28769114e21dc41c88a110f6219c3a387670aea05144b2855d0ab610b42db906127963214a318c1b201e42ac19e8b4b10d22ff425a868b070e2f0a642c8a710ee22844338c35190a2ccc95b8c00a0c330cca318c3c92cb09644b2412f85f60c0485b9794824f05a40b58127025d35de4c391e50ed2229c43b876700b235dc8308bd917b62f4c30385c906b62f5436590f18baa2f82830cd77281e0e9c4e389cf139a173c3d989c320ea473a6bbd1ff1301183e9ae969b0c1e541219dcd77066a2df203ad4570676032439e8074a01f30dc6198c350f66306a642cc3d188a175460f86032c4231220f7c1ef2b5e558c6424fdf88e2108c2ac4eef8e7e4a1a581c6091605236e35888da91671d9c45940c78ece031a5dfc3e320c125964b2984323b9243628f96568aeb610c5df408d82222432045c08d01150f061e0857499ef14e4b6d43b981ee0ee2671c32b309d07de07a81f692eb4dcc4ba47c78e8e1f1a1edc03f07b52e7607d950295c7596c5ce4ab585225df219dd44706752a0eb2d8ae28f671d5c3d9496f92de47c24c3c1cf281d07be541898703de2af252bc055257d28debc7973302d102d671381472e560d4455a80b492cb610c4b2433785020d1415b41cf839e094487b833694171ae4055980a866f073c12886650ece19a445983371c4e0d444cf8ab504a2389c1a8899f288a199405a844b257e468c2dc8a56933f01340238a8d056d02d61a88e2704a24cd40a38a37151a45cc05a4337839e267c50580ae85ff1d8c39e833712d102be35c82511c4e5ce41bc8b65257e02bc16bc30105ae0bfa5b2c833039a0b5e1a282d6956b0944921955f146d282e0e7870b133f282c0e7899f2e721ce439f876724165c5c9118469241e17442dc4a0b9416267c5b24a57ae721cf439f8e2704a2488c0a08a57146d282e4cf87670b6a1f040e7866508965ce439e873f1c4e19a44598251142a1da49059717114e488c0a0879114ae28dc19791cf247648c43868d070a12282a52bc669151a193c156842b098605824cfc1cf2e72389c3328251266a051c4cf8ab506f61ce439f8559241e114c52b499f839e094499a86650ece19a445992a7133d28deb9c8251056e4724875944301a628da64ad09d20de1c148504c7f8e7a1ce439f842b2b16197a5fbc9bb229612ba5b2c5d5245129965328ad3886a10cc5014ab58b4e2ada46ec75f11b91bce3798ee4839f19940e7453b8e7e14ec29c896107252ace5df96db2445073e33481ce94cb30342e58bfc944f10d45fb499f9586289c2e7899f179d289e5348a7114ca10ccc17499f8b9e0e9c4e148d18c2a4682062c0c52d9d073e0e78767144e23448e78c130b8a173461690f114e5234651381cf133e1d9c5698f4b11a22acc60985cd14e64d5c8d185dd272d2ace7a587631566488c01984690b724842513c1cf0ece2b4c7a58b65144e4dac87b8145027e258464a8ab5087a207a513cad31e9649dc0e78a27027e05148e2898b250e06c2513d27707220e541bd935b144e25825b2cad31e9649dc0e7899f29921d9c45985d1237e30b42e385c914e60514b679335244610b411796db04f233da569c1cf239d267e0e7899f0baa29f66168a638b8a304a4cfc5d5133d28ae09f8ce2944f5b6c35d499f839e178c3b380c311552376653899e915730b43f8c5c914e5030e0a28eef01851f9e9b9837726d604fc54943f381b20fca19bc4690cbd073e46e87671166073c3f38337144e28ac64a8a150ed222ac41088a10fe2298c5ed89cf186a2d3c2c490af03d2) (ReplayFast.packedGroup 6 0x260e2e980e88edf1dbc4c1506180863a1c3b38cd320c2485c1c78395257e1cfc00f805523425494b51520981a6482290bc04316363a1a904c0e3041145ee35a843f26f1397e1d5926d101239249318e5ea00b1d249b983771c0d211670f83ab101a1e6c422956d30264c9a422c80d0f36202c3e688090f6a21148bd8ff330263f12743c7670cea073c33f4d19a482504a528c2e92c851d8627687ba8087010c7438a51071e0e541b8873906f23d2c95f85b50f8228dc02387610cca4c7c1a58a29024a12ccbec87b71f7a05d47684a2993fe290c5148a1d147e1d5c29884590c0e1afc90b476194a20e5495f804d008e015400f8a37008616d47438f4b071e1cf439c90f70cea2a448018125200a07f468c858b056e1d842044d198cea0aac08b816121e6135468c4117822e433c32f5005a1fe4a1c9044a519d0e010c158825904ae0acc128867521f216d48028f4b146e012c548858b2006102400691af029600c4228846d14a148262368160a00b16d451b812520074b3450e4f45872a011c3dc979f22e93b26087820901c60da2743c0430cfe528468c47cf871e1ce439f83950c121d2495f8cd30032007c02a90cf23424bfc20784090f9e602258dc62f26b52c5632592f721ea11d2586d81d1439267e32592f691eb19fc12e94a125fd010e4cf92ed133e23d436690050cf2010c37b8a218baa16c205fc2a1053e0a6480140438d9a4b5c30e83f9071e0de44cf82870d9a0e541c18a210782334c2d892bf2942007c01b8055009a3a1c2fc84712c5a02fc0218e1300460a4458d8b0d163a3b2458a40bf9e8a02fc20a8f7b02ea4cb45864e87a5fe383e2fe840e80873a047438e0f1cee3a0c73f8637008546367408e8308ee39fa802c8f50d9a16c4802915126653aa67548e92a2a343dc36685b120171754195c32b231940161ca92bf003e1b342d8838f0e7a1ce439f90f7133e1d249999001b006218c2ef91ae9e8b0a7c14c900b20021a0c8024e9f8e9247dc39f873d06ee0e347a248f59d3e1d6c47a913522534c642d848f5933e3a7c47a831f0eb644d42d8903506d21754b8f48f5a34e1d6c89a85b10cc644a4205810f0bfa4d6c179836923ee1aec18d873d071a3d0c47a84d4a253198c18e914f206a41161b491f701aa1cf41bc915110c540d6179935aa0635154a114ea99d1a11dc7474e999d523abc3418e989e7f036c79f4f45a29e1d6c98088f9003e3cfc00588629e7f46bc37984f930113a7e4cf88c30cf1387e14c86c58d8a121423f90448d8b1b148254039807600e40004e1b9c32387c23b8e1a9d2340c4a2090349d133a8476886831d99398e75284771d4d332e9048cca9c273a247484e119d26398c9918e9e9c17384470b8e0b0fba384a79dc2b3072a011c95f499f933e1ca2788c0011e8a3cfc0c58f3a9e133b3c0bc8e549e0f3a7416f8e7e933f19c4335899f21f23c44366913521d20ac412b82b30e72103c2048391235e052c239803108a229468738160817f0ed4404880d22ee1e6c5288073158202fc78395351e113c467889103263a22d4894534d82ea4cb4ab64ef39de655b29a5c1e300c544a67889129266717e42054f2d876a20343cd8073158203e4798847b1e594c8e3ee8eb6a25319ac788931d08c619c4881876b2252014c98f834b0032267c87c9322a65b1214993c47b1f654c8e991932583c60fda991c5df1dc907d607781f4a63f1b8420451298e92052c1bd812322514c76788839505624c662fc840ea6274c343cd880d076a3cbe98b817292b33cbc989816d1c922564725531782fe05d4bd6531580aa015c1ca530d9e424c3491281752f5a05ca989ce2f12b238c2797ce0902da0002788c5b10d9a43a44cf9312807f3c447908ac100e600fc7975313a1f20ac4987c40f1e2704042044f119d9e3ab49d48ed09cb73c4c23f8f109c87390c8bd8e5aa61b3c84560922500014bfe08992fea617155c97e93670d754c1e87090eb028e0e52982c6c122214bf62ab8599887a166269dcd3b0b42161c5144d3b946a163c69d52f5a4ee15642ad843d027e4bc677781b0a5db470c8e38394a5d71ad48a352e98a4e0582973c0e701aa43fca1a52e3a20245341c79477072948ee3a4923aa5b702d433890f726d6095c124813f0aae4a8494086bb0fde128c26a854b016548ee9b9837726d6234491d52d788161024087923ca5a31cf421548d18e7a184c46852cd8b9a263a963c23706154b0e2848814a583317415d8b6899af1d54af04ccb9996335a55dca291a7607ac55d452f8a1214ba95ec2bb16d91f6635f87d8a5771eecac6840ea573135435d51af81ce46ba95ac1e3014e039c1fb52a7920e6022108c38f0722014c1084d259a4a5dd469849b7886a14c44db52a38c6246dc1c7477b80aa1dec018814aa52f02d403a867ea5172b442e68d2ea50f43fcac65243a74a10aa03ad4a30aae01d291dc5530e81334ea51825d14af295c1ca499f86a2389cb958251133e4afa664ccc919a548c6207840b22c34e5c18e9160a42714dc1d3841b0b85293e58b85cf149d0d6e3a8835aa4230fec384520b8d821b2c61f51dd982e173453b51cf8a4217fa194c3290f0933b65a285c516912f0e5e185cb0b8a33b259dc1311511054e984815284cf1acc04b809304ce0bf259ccb390b8a2cea62ac5c718a92a262169370950b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c05c80430cd619942da88f714ae0e3c87b8395056e1ce454892bf0c9e0a04324804d02c2328c46486ab0812149cbd7855499471ab4acf48f7817219ac021866504ae09241288e11194622cc47b4e118c22112c228841b0d564b740188ad71c170b440a5936a99471f7405c82510492095c33585b50086045c0b090f30c221d24323864b0d4a45e4bb384088fbb02e402187dd1212440c64fc4ef0a551f7608b9287081d045e05c8a37051a010c1fc838306be0d741a8834b193e3ba452b838f21ee0e5413587390e7a0decb7992bf003e00dc0268ca3022e0a2c33a87670d9a16c44848ec51c16102cbb788f10d8a38449a6918d0fba2ad447a8eb09c231b147968e5e9c17412c2ef8bbe822f3d2c1af866b0b6a2a440b082ab022e2424bd74ca3a1e658a43524c9f856202e264dc8b313fd1f767088e0b097a398474e8e8d0fba3ac264ccca3193e326ca268c98a097175c1fb47ad850203a420484ab0f5a46ba822c66b263d402e87986470d494006135897324953efe225897325b93a7e29584f118e6036c7df4e99a7ca1a926aecd5d1d26121c8234d5d8912120c74643b58ece34cc9f283b5007f202c40687fb0f3600fa699c7370c2e12b421540b9a5da02e2686d0ad1a0234cc6868d5c933741348248477209d1a7ebae869f0e7a47da05cc0430e924e2c4cd80b9008619fc52b826a933702e477480430e921b341c790f7072a295c3b585b10e7e1cf495f826b0032007c33c899b040a07f455f90cb1c7a400487984092de61a9271ed5b130124534204499b8172010c52b826b0cf20e5495f801f0d9a16c41c7873d0e7e1dac87b8749081640043748abf246102e605c804306ee1d249b580530296047c1e69753304925fe879864726b123d65138bfc908b1aa49ad4645864a0b420fac69f0d42026417340b9817221142da867f0c5e097c12e824f0086057c33e81f50e9228dc3e086452e921a7a322c6490c8a2fbc8bc800d12fe17344cd4845817207d4021874908120754422913521d21cd43ad91af07ee438c93f83230c5e1a7a422c0b90e9247ac0fa8409008619e42d88205157e3a7a0fac043021e4f840fa88450cfd07d612e81f4908b043c3a48771157e440435492d30cf21844ad890f30d4907d6969975c8173103c021874927c202e42da867f0cfa1f040af88f504ba097c318862f24965d74b7a836921e61914068816122f205ac71e89c081731d2405c90e92462097487140b988160c746c28a370ece4f848d3804307f21d241c185b10ed617c49aa836923d2035491892cd03ea097c318862b0cc645e42398f39017227020fac6790dd2411205cc8451c3607d41d74043808602e474c900b26a640be3dc8394a0174bb474cc0b91dd2010c74c900986be19a498f4e99817243dc05c904b0d9a1f048308ee905aa3a64021839522aa2a5c78b84092fb62fbc56a4967a29a5f6c206429d853a259c742829720310a7681c829d20113d1602a91789e173a14817847f2059266602a845091832304ab083c1071d02e602180b9224a471a05cd04b008641847a287c120163a643a48383146e1024885928f133219bc3348257054e43e46c2935b0d621c3c05c909b001a3c2c548509b8896052c018847102c223c24ccc74900863a6482590611e8a1f048058409251e28dc9ad86af0d621c3c8fb867b0172112c39f87390e7a0ddc1c69809229e2a4400690f317de266c84d89989e8b19cc7a250619de2010a825ce990bf216c2805ca9700853d1633691350e7247da79dd7f720ed3a6674c80429e3b0e3c78cc379263d3c2e14683f92baa1ac42258e430fa2397a721ce431d293aa677f899f219d3a8e02982210e82212430682649c874124242904e8fa30a6493683ab101a1e6c5608f19090a3c723dac63125fd0c3618683151d4507d63e8880910161ed43e681f51c8521163628299108a49b407680f51e153a6654b840e97430f945d04e91852a0a6474c4e139c260a847484e8f995232f267eccfd1d2611f47474cfd890212248254bef97de0a5414c8eac97df3a54150903895a33a54826847f209d2a8e07b8297068647b40394a978e3a4d6a021c0431e76010c8a88f448f9f34bc2188cfc8087010c3e78aa31d0e4a2a3e7c7cf20c22a5c87b838f06f21b34335931f26964b5a362c6c51d512a5e3e7804304b2095c12882b11d0e103c2048ad125161f3c87c8043226a43a43358739235e0e44239814b006211448738161152d2b463e782b104b2094474390f92632010c2d88bef15a217246ac4befa1d24c3a3e7d00b22a21b3433f867d0c12010c3a48a57071e43dc1ca8cd30f9e1cfc39c92bf003e2fbc0b0846d01ce035479f836908112a8ea508aa2a2a3402c3a48b1b21c5402e2d8900b21ee45442ea85f9246145462d88cd30cf24ccc80585b5072a4afc00f838f0e721cf439f90f70b621d248a89000a0171d248f585b526461dac96685b123ee19e439e837904ca007c805840b081208141b492d301ce218a805c3770e7a1cfc2da85b10e92402c80053238b6217e481a840ea63b273c20a8c00a5ff5b5422852cda202453c2045061ac46010e3a4804320c20acc932c38f072a1ce439e804722f1498e018801f0295485e95f83948087010c3b385b51d0e499483081cf04b24d9c7a592bf00aa4de435a931f06960d7454d892d03fa) (ReplayFast.packedGroup 6 0xe5402184410cfe60ac951826a8883010c1ca8147071e0de439e87390e7e43dc3a486cd088216b42ab826b157e4a0433c8f4b23561f5487986470d4a0b44bdb920908151f5639e873f08561a3cad84117816a1d249c58116848b43cc9f29358822f02d408b88450cfd045e08b8043016a0914ba24517868e47f470d4245a59a18443ad87cb0cc648ec2d6915725ce218c37492310202102408792d2822f02d4356825d0a2d02d602180b5048a0e3c1ca8f4b06f2051c9ad91ab022e10f48db86bb201209141ca8043016a3d2c1c78117236e155c366935b028e0de48d5843d0d76106439e87390e7e11043c0c70f2971045e08b82451e96010c1ca8147071e0de48d587d522061e0415b834b1182175c25480e891830914705481f89aa301420a89d28fab010c08b8245071e1cfc2ac931926b61c743ea85d5022d1f5605a8117048a43dc9188043071e1cfc3ea47818086045c122838f0e7e156439c844105564c62220c74925c6600c204424580861d242208f4b048a095c12495df24ee46ac40f86730cd223042ad838d0f02481a460c441048a045c2fc9352903f045c0218441048a4d4c7a592770fab17e42ac4245816a3d2c2208043048a015c46088692dad091602193850882045c05a80432d9a0e3409f8f4b0e9216b44cb92cd0faa154c2d68245121a207c9b28ea30cf6192c1e091ac8f8f55b499687c6903f1c748a34809903e264a2c6c58d0b9e261205cce891e42202405c8aaf82ea0eaa404c809101645dc3fd921522ca414a3eac71f1c1d110602187d500ae3d2c46080b51e96010c3ea805708822abc97a9260955f015c220874921c511062ab83911e9625a497e935b08821aea3eac0430faa4e124cbce1d17e525d616982d501a6038c07389748fab010c08b80b5163616b4b668553071a04fc0a387490cfe19d41248f4b2356234458a87710856128c35d4245a34e472a08bc043022e0e3c87b839506f223e40a391ab048a106c4dd4245822e0e3c0218245016a43dc1bc82d50e7e1f542ac481f882a2bba3eac043072a051c1c7886901760de487b8a3707f21d241c185b70ce6199c3369281251e0a1c38e840f08124e8c080813d07820d1c70a8ad90b8e2b6a122c043022e0e3c1bc8395028e02d487b88f9235609148db843d24c1091608b838f0e7e010c2ac8043022e0e3c1bc8395028e02d487b88f923561d242db8771048a19c45574497aa02207c7794245822e0e3c39f873d00860de41ca8147016a43dc47c91ab0b6e1d243b884c10ece0b5451b83f907064b9c65186bb017618743318473050e091434343ad817e05d44cb42458d8a0d1c8c68e1b0522085424b82450faa20341d64ca3822e010c87b838f06f20e540a388f9131646aa40fc1710f8f53f472844c18a4e4aec26084ed0855045e0218ca3022e4d4caef881f0f8e16dc33481d5041203349ba824904ae46ac20f8749071a33443c0c7810ec9328e08b9365022e010c43480b522ae417c40fc7c7103e010a3e3c1170ce6045c05a80430f8e44d433687370e72455cafa8391028e554264ecc9d082a27ea3e3c117016a19b4021876b0f8d0d1e36281cfa69a1f4208bc117068e073c262c2590ce90d1e262811721d20d1c1588163081d0d1e02183470cf113160e7825904ae092415884c492372abc3b848f19dfe130421544c5808616dc05a840f0812075410480cd2356131448d88af955e451a262c04303aa082406685b725b604020e7c1cf00860d1e3179146839f19e408bc1170086073c1a387cb1e964bd4553411780860d1c2628057115e093c220941f2355038608b80e09183093c22091aa898b010c1a3938487831b1414a8e1f1d4e41c423b8ea4868f010c05a85b70cd6198c3ad87c6816b010c05a84c511820d1c1e086cd0cf90f0603a8678868f010c26288c1016a0d1c9c388f11c210d1e02184c5072a23041c780b519461adc35c8e11068e103c204831707820be2708c6cd0cfd0d1e262838f06f2010c05a914d06ae0d1c1ca81470e7a1ce446085b70aae384404c90f3235656c43798c7e9c231314705c0431a770e5487b89ba9997387c8c64ca3871e0de439c873f21ee1d24b908ca305f60f040c28cc9a412101a651c38f072a051c39e88c1016a60a49ae87d30cfd1316021833d0086131412e80b50cf132661ac86b3268a55840ea920921fe082449c811105fa1c8c92c967491ef332c66448f18b5a4a5a262c043067a097402180b5098a22bc2d6867e898b010c05a825d098a22be3e5867e898b40d4262935b0d72010c05a825b04ba09342298913089e106420488d10e9216dc3ad92a68aab141c2868a0c898b40d412e8043016a102420781d5098a4c649c1867e898b096c12687490412033446884c512260e342ac87410eb616da08bd0b31a75010e3a4804324ca3464021406992da446c352800b081d010e0218749271601a205ccf9d115e3e52034c1170172010c2aa80691dd2295c822826b0ce9232609e8c98905f05d40bf8f1080d3010c05c825904ae0924128832500d2242447847dd9d2a05e4723418b8fba06240ba8fb51f7a062c77d47dd831205d47c643258896114420d86ab149200c430b86a3064a382a034c0430172045c2aa825704a201a43ee88c902c101a6879847108e64f94417803101ce1a940a580690811232608b91288aab)) (q (ReplayFast.packedGroup 6 0x1a41b785b1076a4d5c8d1831d09920bc408282b106d11326021829d00be045c034836f0b6205041da91a326ae0c741c6813b2842080c3a481bd03b60f2ca36876b05624ab475185bb09a90ed69ab91a3063a5084101978323e243dc1c780332dc21cfc39e88332502018c89081bd06d21344264866b24850dbec2192fd2d9d01a602181170e9201a4281836f23d6140c0a083b48a07468c101839522ce5c4a1b7c043028204ec08b805f00d2468ca10829d0e920ed41c6836f0ee20bcc35d82e70ed6080c0de85bd0e810ed69ab91a3040643dc940939b037a018e0ed806280d3010c08b805f053a16c4c2181452d9e4cd450d966707221544944876b0e7a0c349ad83b503fe140c71382b12616102403485e72569140e0a2839126b65b3c98a984309e61cf450d93350e9235e433c8abf05e610ee9538408876b05149ad96cf262a140c207411780be010c3a485b7040650848d185b5028a5b3c0e093150ee24bf49cd405f822e1b344618043022e1f7c87486cd0f960a743a486790562102402f881b2569017e08b91350d9a0a743e586790562103c39c839100861d243b881b903663d2c4998251054e0a343ef81450b2e28dc11783f90706114c29386bb076a34cc87993e5011610544648e4300be1f440ba843b1e111f467dc8fb11cad1666c2181450b31114e22584532512051485a8f910ab5045e08b829d00861f7c3e888c10c6210fc78091f091831f4402187df022e4c5414e867f0cea28dc7a592f52446107420d897f04a223044c3841f083a00c4019874914923efca0c837704ed230614e867f0086045c51b8f4b2446107420d8125118200324bfc67f1e964bd43ef897f024a4d6c35589879d0e2c324bfc395118306cc2e147d1853a010c08b87d10c5a4d6a3e8c67f1532112a260cead20ee11fc8394117822e528408b804329463d2c4b7801f006628dc7c184c1225a15fc14e81a50fa2265c12c83f10cca09ac9bc90f706e21ce498f939b118212cc09289fb13ae27e451489fd130e269a460c6f711ee3b4485090a91f7a3cdc0ba92e08fa3045c26081610fa219949d147d1822e010ca518f4b12de13040b084231f0644b42bf801f006200cc51b829d07f21d241c1867d162a193c325897f08ce0ddc721822911823b940ff840f024a04143e884411d9d2306896923103f217ba260c0430fbe0a7429394a1022f010c3ef8043022e1d2440d8f8326b61aac14e867f1d0e28dc7a58a91244613040b090f309aa23044c2c00d13a523060dc81251619130633a86130cfe4aec26084ed09e21cdc39f8825071d045e021829d022e080c89684ef2e6e14aa08bc29d0a4e1d2402187710cfe19d41468a371e96488c00f8117054e0ac4128840f08121aec0fc81ff219602dc46081611166326c0c587811e112306309803321e6119c0344117853a19d433f80431e96488c309803321ee2a440b090f30c8e193c15b83512de6045a3c0ccd51942142c661429d853a23043c09631053a010c4608781130a57d42254985b0864cd497e867330625b5a3c0c0430b6a16dc0a2971326ca01444c2844f08321e024c2d84325f91e069b296110e921e04a7596d68f034d940a2971300a2113c20f82032c224a244b393490e721e048a348c1853a010c9b28985028a42d4460855a930b4d9414e907508950a7614e80432d9e16c454b91a2853b261414e8ef126ca27d433493a293eb455c94f4985a6b61ac43a4928f00865b3c3ef890d82c25a1214ec7492716010c38183f921a61b343e0936526b63bc4947871d0e1e1ac489680ad15220a741c786691e310a760b0867b0c6a193c14e8e4307fe40a476190a120de522c18a80f723e9230629c805710c721a4227441393fa27bc28589f4822f1a9435d40b59d6611dc75b4043808602d498392ed06ba104a05ac749016a4e2c08b4845831205e47284555a2fa1022186d3150132106c8d5411780860c3498a811728ae0e3c87b839506f2058e4b989ba822f010c05a8117061a058c2aa8f4b24ee156c1869315022e094402180b502c609647a582492356106c93b86750562057c3a4838d28321a94204939f0b851f5613c93d9147915560af85b70aae24249ad9103072a389c9b5936708a65ea412482b1174e19d42c58409235e01a20b1c30d0086058c1ca85570d99058e1869315022e19c402180b52f065e8422982e724ee4a244b982510562103c204855521d2058c88185d300d11eb64fe89f913ee5134500443b82f23ab47328ed10397072c21d468f891211fc7994555af42155c9b58c80888315545198509140d0c3608b80b500860c340af8441071e09ac39f86750ab20e3c1bc8395028e3d2c8d587390e7e43dc2db935b0d5a1eb415b96f3201610ac347865e8f5b440c15587ad03fa103a220c30d022e010c7a592770ab2045c15885b7220648f4207430d822e0a3405a804307f20e0c3b3866b2f0611041c790f7072a1b3451b8f4b0e7e1cf41bc81470b5a149c8d59045157e4a04155939b2de6145c18686868a2f43cc74c430d88561b143478347231a0c3494e95348883010c05a9783022e19c4335828d07f2094412b8249054e0ac47a580bb1226103c2048a372356185c2ac87670e920e0c2d6876b0a4e43fc3a0847306ee0e34080911b027a1f1c28b931302da38d40b94117816a1d249c58117016a) (q (ReplayFast.packedGroup 6 0x47412c825722d61354c508892823b4e241c78535060a26aa004c23109e600e402187490ec611ac3dd843b0dfa469c029838d023a09749568008823b0e343b1811d23ed1bf61c78305234219fa21dc231008611ac1a5835d01d217940214231846241d401c411d871a1d2448b8ea30e8204742dc8b0284633d2c21d82310cf91abe4bf87ba846313cc7a5843b0462010c1bd87390e7e43ea29ad17b0ce910ee02184f308760e441c7805308c614d221dc0430ec610ea29ac76306ca16e439344f389e600e429a90750cf914d683a80430a6a19fc9b4838d227114d6307867e89e700e483a84f3098a183c33a44f380723d2c021895b131613ca01cc03900861db454d41cb83960a7c14c900685033b249184241878220220d5c3c104822b52072d2d3021e102c3c1923080732a6c07281ab05620a0401c93891a7500e654d828101ca06ac01c804306ba0d2c7a582b10cea0e541c792a3028e1cf44b4970b095214d2140c1ab01ca0a040218f4b06960d7423585358bca03a2279c8d1132a0dec1bc92a0850306ac072828100861d8c158838f08771cfc1bd90fa850306ac07282b103563d2c02188d1132a0dec1bc92a1003e1d8c907874901ca0d2c1ae8039072a155cb8582ab01161bcc9a38c7e835706ac54d41cb9d060a4474941ab807219f401c81ab01ca010c01c81470fce072c1c691390cfd072e33f838f06f2010c0e5846911f244120e5c38f0e7a04fc021876325c614d4aa4865f0aae01d418f826b12fe178c37e40e59536010c07281cb072a09241c8837b0e7a1ce49b5839526e22e9c8ce41cb81ca00e40e58379071a0adc14086d719920a2a140c03901ca072c1c682b700860a0420481e30bc6018a1a7c47b2055072e09f81471e96010c1f88a930ce9039601c80e503570e5433f863126e103960d580e5071a0de409f803900861d24882867d0e7a1ce429a84692a92155c33f826b087506ae06680d711fd039609f8147008600e47a58a930cf900e601c80430cda19cc3b680e506b20d8c8fb8f4b06ee06ac0e591af21fe102a0e5c34f039624a2072c04300721db4336844b0e924a3c339866726ee103c20490ff2412075449c82890c7e03941ca936b07ee04f42b5878307821c8c99c880922ae5312072c0390cce010c3ae8673081e482420481d521fe24e43368749251e1db4072846308121d241c791f700a63264359933905fa45e436d91d119c5039620481d500860ddca3f403980722a6a045c763194e197a01cc03906c6010c7a581ab069e0d7c04580e521fe102c9cb806326d6014c3f393650cf50c1698a84f2839f56d4b7d93888397253490f408b80720d3c7a5808b129a102a045c039069e0d8c7a5911880d33574721403980d216e4204840f03aa082406690ff23f2482449c8703008615841fc8749070618fc0e79315130e4d94778938b26b60e549b583912aa65b6454893df1b0a0fdc279828d0cd21dccbda93ff0e1e022c01c930d0f362034557403980724c343ca879d10521ffc79781cb1f1e3e2c9d48f888397072c23f830515463e620e5cfb31f764fe47db408b81160e0c35787e51cbe3a5c7498e5d03963a2a3f2c95902da1fdc71f8e2f1c7220f44f346af9c4a392c9dc8e091c821f9472441cf808610240e7840f03aa4824a3f41cf881e10240ea863f008601a42dc857d0412033487f91f9241224e41e883f90e920e0c1bb923f26d643dc029813f0fce4d94778938b27fe4cdc33d8249254215ac2b6947b0d0e1b140e7881f00464f6460340698086102420781d5241201a4a3f463fa4a25ccc0b240698812103c0ea90ff23f2482449c8377247e4dac87b916d0c7e0964357894f300e18c43918831113a01a44cb89a7052a3572034c06922b922765f788089063075441893aa8c7f43dc204840f03aa4dac8b68053247e0ddc1db820901d6033487f91f9241224e41e88703008615841fc8749070618fc146895b2e560a9c1248365271625d487c8701221a04fc2ac895718ce10b486b874b13ae1a1c67e889d091212040c491fd1e612276a7c89fd06861fec3fc880b107e22740bc83aa913b5f247288e59113a394a4feceab08fa3a9a4ebc9d713fa062c4fb89fb305a27fa4fece211d9e3b3476384b71971275e56884c1060e0d0c3fd87f90f3246944eb868f14262b040ba8f948d1f1a3c79a49d79c42284c75049a7934e275c243848920d9275e75584831d49269e79d8eac8c7f43dc1bb863f0d6647dcb6b93848c7f43dc9b5805300861d24391867b0c7e1d8c3f391788e3f17fc089871f193d268647680ac930f155cb9d431b863651f24bfc0e701aa0da2464c5dd0bb224a2460d08f090a41fa2a0c7492b665aac2a047d18fa202d605a847b090a420a3e8d07d1d6211fc83c46098c22140a2ddc92f0e450bc612786090a0506a673c8e0d08f606b400082f103523d22281d57b221200d2264c48508fe41aa1dace351c750bc67a8847b1ea50a763b192a68483385414e848508fe41ac82d824120490a7670a907120ba09046bf4117822e141c2868b1c822f2ca42848b1680d301a44d0859f133901a62d285a11655017e920902e8087010c02f8d190729010e02f804302821ee48e190fd21d5018e87b83f680bf010c02f806906de16c410191a326ae045c9b580630375045e08b80692d16010c14e805f022e) (ReplayFast.packedGroup 6 0x7fc0219201134246bc00585290e461a9c89b844b0cce19cc9bb81f907ee0c9c4aa863f07f206e4034838f22ae02e6a62846f04820472034c383071a15ac22581ab2d0900fe004802301ca103c0fc863f03fe10241e880431e9648041fc8749070646bc1fb8a9112aa002c193806907221cfc39c837b017216542dc90fb17de00341829075251e073c91b81b5007e0eaa05cc39106e20e5411781e51e964804b678d79265621a4476969f0cd215f40c680b919f64f646b68b7b1ace5bc463540b9818a219443690bd10c2087c2fa8507110a02e468186052ce2582210fc885186102e64428cfe80d3002420781f90c7e1c0c1fc8749070605140dc85950b7223b483a928f17de112c0b08069039e02e498e40e580463d2c004804301ca0e441c7813b02820cac05682e7053a05043a4875d081e1d040d9821f06c90cae00480e5072205040a2813b071e008c7a580430e920a743ae9377081e102495681f903fe06e48729281077a24cc4248679259a15a404586f321960caa1dec53f28f61d0426a86170d750a763a4867f0cea442491140e581ca0de41bb873d0e720dc439f80231e9600240218749053a19fc33c9377081e10242be81f903fe18fc1e897b7300e439479f8bbf00160bfc71e801f02824c5422b91f1045e013c2478497023a3a3c5f483bd195d0476257915d023a32721dec04f045e13541e98491031a14d4a11903110ca1b0440783bd18a514d62e28cac892f125c29e8a7d0a1a05cc2e28a1f2f022862281c4351825125e24b9183164a28b45b78d471a9a01c419986c11d5d125e5e0849709aa12442818535086a189c3f2886510da21e441d848b091a1c1434288088a6b345429a8d1a8a07345c6ab8b7505764df2247c22f2f065a143cd850319ba196c2474503892e2c945b783331a91125e24b848f8c4e5ae4387429d81ca0de41bb837b0e7a1ce41b8873f00463d2c004804307f21d241469223003e11ac117838d054e0a743b393770cd6103c204857d03ca07e40ff863f2f6e4394281842d08960c147df9281120e134468781bf031a178424787ad11ee20bc71f816d1cb1123e32b8627230614342fa87fd091d195e436883b091e143453145e189e617846a28b6f1a8e318c35f92448bc3189c43288790bc22de46ad8c69076635522f0d44d1851123e1c19313091d140e28193768aab1ce42f58ee48a0715ac281453d901a460a285c4351815140e00f873d2e1616fc251968888d7411415b90fb0c9e19d2072c0230086178c2f080e4823314342fa40e59e960024b67830506ee010c89b8a911af24cd439e8739104a19d407286ed0aa903960048043226e4cac2be96cf0b323a1cbe5840703ca30bc072885d10be219c3c880c51ae233e46ba8a851ad903962e385f5215a3402011ca9701ca0024021874900460e440a082b104ca19fc3ae853d0441008e7a580e508d64404021873d06ee0de41c682b104ca1abc7a1804f0d3e046426a850315224ddc2b9915d0a162f8c5f48415004632bc20997f113ed140e7a5846b05621abc1c68f4306f2099402784d522021cf434f8457045e0cbc021867f26ee15f42b986e90e1e20d441d8867112a189c28191452305046607291010e7a0ddc1c68f4b08d60ac43578f4306f20994027869f271218d42488457045e0cbc00480430cfe4ddc2be85730382178c94084050232195cbc196848caf3a3c32b85c517c9195e65f8cc1198a14d636090308a1714d45f18439197a331c4fb850b02e514d632b817313e104663cd86ab0a6a1f948c18c270a1a3dac8238faf02323b023f2c62710da20ec245848d14fa14343f2880926fa4dfc5e082bb16f120265938071146114d64048535184e203628681730b8a285a29ad0dd0a69202621a87e5101214340b98a1913520c2c4ec48099a5a24f41858b6a8fcb452c5b3830b1a291e6e374870f106a20ec43388950c4e309c8a28c368e1f122c246844100e2045a374c65b19ba1ba237ed1871a3d1ba6688843119d1196e32d8497086610d4286817314051a7e004867f0cf256c496981ff038111ae00480432d9e35e498a8599089e106c1a5835d110d03963a492e500120e3c39c873f072a05047a590f700861d24235831b0cf2039417f45359a9210d468b450389aa28b420a8ce8892f10cc21a8cda88d700241c780431e964cd487b91f1072a04ec235835d069619ac24b81f90bc203a2279cd4919de31945ba887d1aad125e205929b03c6343c140446b8e721cfc14ed0fb08d219d2118d34d092d00e60ba8992801300242e88042801300e483a804300121db401c8749046250dca50924d28da178433c90f90bc617941409209129a3c4a140d0a3081d08c601c800900861f4c331866b0eda4ddc3a491f70e7e1cf41bb837904624b5c88d82810ad60a72140c6ab0dd21a7a118c2811e2648c2004c03920ea002208ece911c250026004811d0cfa131478e411d9e9608c4021846908d60e541c8837b023911ae0218231001200e423586fd00a60e3427982f18e920bc2279c67f08d71d2421d8053071a092432085028877193c15b4009846200e43b08f4b00120e541c891a706f60c1426a8421023b2584490867e801300e427982310ec23d2c0049389023a10ec8d3805309aa10648b5846f04ba25fa21dd38921ee0e3c39f97fc823b4e241a583512c2a)))) (q (q (ReplayFast.packedGroup 6 0x90405d457982c61d2494781ed0492095c8d5800702c60a741c382b30aae00c4003820b0af214a429f45798aae595c0b485358eda2a9a0f6c00702c60a741c383950aae19cc29a800b239204340f6456d868215b423b8fc71e4915b67f481711f41159e7d281711fd914d61c78673072a155c1bc8147000e1d2494785352c2a02cc15b80d3287114d61c381edacae2a9a0b1c29d000e058c87b936b0da6092412c8257220a034c0738913016614b40f680cf27e907b62ab81ed09464fd20f6c4d527e9058e0f682b302c50bfe1c38aa682c707b4124825723560bfc9ba80310492095c48981630ab10bfe0f6824904ae46ac018891305fe4dc41a3c97319010bfe00381ed04b2092412b83470a7e46ac489829d04161d242ab82ff0e6a145c33a85a90ee21aec4788415093a344c23945178eb6584a17fc1ed071a092412b91ab0e9251e44dd41ed800e0fbc14e838704161d241ca838f28ae051c39f873906f24a8411485170aaa07b429a800b02165c7c17f91350ce90bfe8e480070cd60bfc0708f17194a2d7a29ac5350249155639f91b70ab107b689a8191937a0e1c52089b1131e290c5228a3513d61b040f681908a6b5e3c8b6872701c60344234832a8a2f0e3c14e873d072a051c00383870a2e002c29a935d0a8319c455345358e7e0344984971f0a6a034433a85a92ce514d69d982ff855a0bfa28bc3950aae0e3c1bc945725421cf4003851726ba19c429385b70ade0164105856b0829145e1ca80070a2e14d429fc3ef0416414424b876e8a6b001c1ca838f0a2e155c1bc820b0a6a0adc29e8675051616a406980e70a5a11cc20a453d871e1cf439f80070e9210ec21584151222149a29ac0070e7e145c2ab873d0a6a010e293876100861eea29ac557041614a620a84211375145e2b7978e894b230475c449d89aa4e2420a44138a4e0fbc828849713de27c420989f7087241f224bc497030605c472644979ef205d4735448f84a219a41aa446b8e92002c8e4810b01a6002214ed35505390c1633985b8853b0a74182825708d6096c1c8814b0246047c9af425b86ee25a413b825a88d70a7454d441587de1f4411889bc813b149c1058f39137a110483e8f270cb60272202c0310c2e052c1c8936b0e720dac210920e87ef32945e6429d8af20a721e9c3fb137d0ef64e185c713910dae35388810d3905664b9888102b10a76182824904ae46ac4898007053a0eac9b5836b0a96002a1b5c03102d2185c489820b095a49542a585ef09f213f4073842b14920fd41b58987024a0eb434389c70b0e27221d6cca5137d0eae01881ce853b0c1412482572356185c48982590e920a741bb87e70e821d7433a436581c603441b54357add649bc1e4429da3560a741c887390c2e12b48ce4347a35600c496f4341a3fe29d20d4c3ef0352297c3e8429d853a46aa182c305072a43dc3d58a9a86570dacc0a4305871e0e5487b8379053a441217ccfdd1fe21c147f642f188e65b9c28b42af943a172c507429d895a26ea12dc73d01ca25a2120c98b282200d210fc6c71a9d073e2568c8083571024205834b03fa03a20c2caad154a2a84bba8aa8823b1d4c40040ff8c2e07d487a86fe81cb129496e406985761b2c1a040678c2e1a92031c6bf24b9010e24e842a8017438487580470729002617c83010d5a0612003c009000e0abc02f840e8013001c1ca87b9081e001c9798394800f0024021800726ae468ca1994211192078c0058063270e19fa031c7492842468c4649357063a1f7c1b481050bb65c4c13f85670ada018c1c68ea28017002400391a326ae0c7402194212206176407440078012010c0038ef10016286c12e80ff0d6e528ca238917071e47c420c8739250243ea005cf4b0015008e04c809311a610544a5400b8012010c0349137000e1d24860844b0eba019c01180330062007c29f8679194e11a471e970b09ee03940fc81ff001625f420440e5881e102c1ab892e80d33d2c0344067a3e2093412d806680d3001c33f80238012010c91182512e720d4401980310a7e4cd439c846a800f008c9b280231e9600244b7860d003e00c402189170e92001c1bb83f122121d043ae867c800f008c00380e51e960024011896f003e001ca508069081e07fc05b80330812446c02181f90c7e149c9bb87490cc619c448b875d2eda18343a0803107f20e0c1c69001250218b42aa91af24fe04742b581aa823b23dc5a18e23075a12fa034c023000e01a4072c8c3072902e62868c0280d3008c00386711e9600244b794a100864ddc3a48663122e1d74bb6860d0e821d9c50d83f907060e3403481f90c7e4be420287710c5a15ac01996f30a4e5a1436287d1068e2ad48c640698086178c91840079e960024011896f0066010c48b8a1b000e00fc034867d04b24c7a034c0430012008c50d8f4b12de245c01f85b903f207fc33e834b07e203a439c84f9241d001e20780230e92001c8f58394800f3d2c004802312de00ccb79860d003e00c40218917143616e4003803f0cfa0d2c1ae82b107e245ec39c920f2b6a221a01fc0310ec6449a003c6a920025d74b7a838d05e2150400340238046039420480431e960024900840f03f226841fb832703fe46bc00589550c7e00fc89b95f50ce6199c22585290e461a9c03483952602455c02780b880d310247a5840f0012) (q (ReplayFast.packedGroup 6 0x9641bb9739000e1d2409493d7016617dc78f926b07ea4e343b883230b7e341495c412980ea43dc12c936b0aae02742d3813f04ae4dcc1248913220a0ddc3a483c90b7e04a458a93a2825310ac65386748177027400385f900b201d41bb936b0aae02742d390f726e6092488283570e9217dc118899f274501d600383ef00ea033406b8207025101d600383ef013a1d2403a818501765ce41288e2719a61cfc39c837b257e295c3669263009a01640b181ed064a0d043e085dd2a9213e40c9833706a610ea1a0d07f1396430456943258e721cfc092814308ba253400441ed9f0a4ca41c341638ba25e3a05dc18501760e4439c913501760e441ca825712d20964124818500ea001c3a481ed08960c9495b838702c6003480141ed800e02ec1ca825900b20e4412b89690492061403a83ef013a1d240f692b7068200344de85d10f82299483f4341872a57241c8837b07de5bac0c88169080a0e1c7c28efd0682263a0f6c00704b201641f78163001a26f42e887c120fe272c21a89c482c70dec0b481630ce902be02c83ef02c219d423481690f82003405740bb830a01d400383ef24c602ec3388259071e295c337873f0e7219941358193070e1bdc3938f850f6e1f0484940bb80ea498c0038185013a266405d94330cd619cc36681ed05620ed496584ff226a1d2ca1983ef024a0eb44de8c7513ba1de445d898d0f22444485c86c713590ed693184711332058439440bb800e0ed496580ba87e7422c82b8683212502ee1da80bb03531d2494740bb800e0fbc0c28075017604944de83b500b2118c04e85f10352148424e801b006e013412b83f3051a41fc7f78fa71d72105c23d8f29210a15e40d1449d8a42052c059811f13023ca41f9c5d10f8106a600383ef030a01d41da926308c602743a481a90036095c0d8873f0e7213bc295871f01a60adc145864f0e4e1f04652920c8353001c1f7818500ea02ec092809d0e921dc438f86bb03521f041d643b5800e016403a9263030a05841da814303225554003915508ba1d2433a90df0c82192c24e825722f10ed60c285ff0139061604e85f903090d1e1f781d38fa21f1c4de817502da0ed20c8c1d30c7d06160038075013a0d1c1ca83910492096412b837b006a0644a19867302d219ac79c89bd131608bc0c2434780ea0644338877b013a0644a19978f00ea001c1f7834720a2125c86643478322027433594332f1e027400385f707e50a76301861f1666289a0c8c075032106a62318749257e0e343048674832316d42e8809c80eb0644b9c8e270e7e0de488281a90322001c04e85ad00b217e4003833d0b5a389c2d3978f00ea5ce41bc910507de4d541c38f85092e290451d8a4514861814360977f1316283a0c8c29d12ba0a7409f853d0ab20d1c8de81908aab15547d381751d7115be29f855582f20624726453fa11e3ae423f90848a7b1cfc9394529a7160e1c17fc2ff131d0d1e21e92f0853b0a741ca83912d9a092412b873f06f60d1a252cebf02e64c5c726429d813a17e414e449d80b20fbc15b8675218e193c3e889bd167e4d3470a429d813a16b42d3829d000e1d249c5838707de5e3c7c28497131e4adc17fc5cf141d0a7604e85a72f1e155c0a385ad000e0a7412c826b0cca0e3c4b489bb084217dc1c383f305fe27fa1f9d3a508290a7609f83f312c222bc09f83f3053a25821f9c1470e920e3c4b4891b028e25a414ec5530755090659f8e1502ea12fa108d7af0a56039c1688e9e813b001c105809d019a4dcc1f9800b02530084a068093012a3ce44de8efd118902be4de84a4813b0274094973906ee0a740578a9a82530274b9c873f06ee0de47139105025206a62aa80cf032351cc4dd41638e724a4a094c09d1c4e5ce41bc910504a21cfc1bb873908d6123c003837b041601d42ab81290b5205a429f85292e72094439f83770e7211ac247873d0a4e010c35c853d025d04a6b9c8377000e082c2db80590cea51b423485270ade105204ec29d02c643e40b1829d013a04a41ca83910566001c1c382110e72001c89a83870b2a06a40c84129893a001c1c38129042319cc02541a987de082c7c28eb903063fba094c00707de0e1c1058749017604944de804b0ce219ac37b86cd04ae052c89181210eba165c7f790931322209c3608a7e8177118c00382112f1e45b439c838d241e03442bc409d82c60a74094839507220acc12b837b049209042dc8671060a16c400383ef089602ec0d4809d11d106a6293800707de082cb75857302ca06a4b8e90510cd63bf447b8a791fe104a60b18129093b011c15992be8253058c14e812904ae1d242dc8671029616c43ae91790cd6448a094c007060a16e40f688e908c6082c52b92bf009a2a6c24e812921ca0adc069943c893b001c335849c8af3038c1b2843b065507b62318007042245b41c680e301a219ac1954163800e0a741c3820b02c607b41bb936b0da60d5c06993070bb219cc09285788bb3001c9b583770da6034c9838357070e082c3a485570ce64a3c2db856b05fe15e64c785c914690bfe118805883db07b49ba8147027e001c0b181ed0ce60a742bc824912c2244c06782fe8af3058c0f6829d028e001c1c3838f0e7e25a433980cf154d07b60038163053a0e1c0f6824904ae46ac2bc8cf70ce62a9a2bcc1ed0492095c8d580310af2) (ReplayFast.packedGroup 6 0x13ec00387490cd60d5437f90db0f1e11cc07186ad0eba02dc005820f25ee0c1415b43f78012017c21180ff07ee108637b8469066d0fde02f841907ee107e12c826a87ef017c323867481ff0264210922280bf017c83a80ff00be00241fb841f089b19ac37b441f8ce2110498a859908a200cc018841f031209447d587190399110635597192e86101691180e58c2e09dc07243f781fe017c3a4924d0dee0fdc004805f0b3203fc00396592446107401f833687ef00240039659244600cc00f861307a7151421540ff8012026491184a300bf017c33980fe866f170c27e91b2854b29741549247050a14c430186250a9d03fe02f8671054a002433586f701fe5ce4128807d266a112a07fc05f0cd60d543388009000e03fc2258453280a051489b8337038103fe02f866b06aa002c29382a500125b3c07f890c86ab034c06a86fe866f52049fd40ff8dee1d24b6785b100fa0e3c1c8824904ae04ec07f9431066e488a07fc6f705ce1a6434680d901fd01f639f873d00f90566003852708a6118a03ec42b2862488a02fc05f2e7209441bc807d2f121b8c1aa407d80be5ce439c873f04a20564004846b2f0a01f41a9d387089501f6003835280bf001c004815907de017c03e43b58c2e0daa02fc0072f0a1d2438a866f0b2a112c02c816108c6002c1c780d30e7e1ce4be1805e860b0e340e042a38aaa04a203ec00700120564bc282a50e921654293805904f20acc0058395071e0334069807d2e3e04ec39f87390e7a0de491182d102863efc2154279800e0fbc3a481610a7e112c88793150c521134b43841d1f0a09641c3838f0e72050a0acc00700125964911815904a24cd42dc4159854609e400f80310066002400385b9028a5b3c20f81592d1259d40ee9405041e0702151c66904f309e400485b912ca19d213cc613000e0a9435e80090e9216e428b85b70a4e25940a296cf266a158402c842d1dea1dc435d8681045e18d42be83ef220e0a9c13c84a50882444c844427994ba3e1413c82a30e4a5324bbf8c06854b0c140048099244600cc152978904a213dc1da86f721b61ab409743b58cd60c140048099244600cc15297892e721ce420d82512d9e109c00385b908d60d4e9748058860b002404c922308365b3c01984f7000e0fbc3a483b5060a0e3ca3c83530b620f4c339866b0dfe436c06980e3041e165c02f83f687a71d9423184050db2149a142c28518490d4e3a4891900120264911830528f20e3c20d96cf000e0f4c3b185b906a61c44231c059082f0acc0b04405870e33c21e9c41b066d0c16004809924461ce4182920f00660ed420d96cf09ee001c1f7859700be0164339866b179a1bfc86d956f1949017e02f87150a4d0ed634d82d480bf001c0b091c900be0ad41598ca51e2e2d02182c0090132488c20d96cf060a13dc2d985ef0ce612b4b8e43058e72002404c922308365b3c213803121f60c143358353895a1bda1a0cd351a5634c219bc75d1abd0c9675d9081090a42420c2cff1080241a20b1c163030a3482191cd251a590bfe52f85cd0553305c5e883d5177907b637b88f71686408c82c82df1e5507a639e873f21e6490c23841cf895a150c215418ba0fe415c3e78163030a4b020c4c6ab25ba191434e4185886210d467c4163886610d4672414384d61aa44b985f28217507c1d592a0817721640b440b39482276c52189b12732291204ec1eb03d2322a03ac0e301a20caa004c09d00ea017c005810d0bfe01d4005807d00120acc90b400980ea002415990f6801301d400591c901a6042c3a480b32e72094439f8739001102ce03a80b305660e3a059c075001603440a9809d0b4e2b1c2d6810d000e4f5c8e4805f0e921cfc1bd80bb256e4e2c02c83871f0a484c64095b501660bfa05dc07500161cfc3a48739019a01f44b4837b02860aa4b7e80ba828701d400580d30e7e001c9eb87490e725f0c066807d12d20dec1bc80d102a602742d38ac70b5a017c146838d0286400433283872e3e0a2c7c287b720b23fc47d48fcb208605c49334143931602ee3b881cf0d7502ce2b6856680eb0274003828d00ea0ddc87b936b2e72092412c8257016619ac0b18673056202ec89a873706ee1f149b5835721ee08bc9b991050ab21044067842d0832513c0a1812907a627444e689cb22be27520a1c125028611748f786ff1dae0fd40c2818b0fba062442281790f6239620c4ced10f623b1a0c2c56f030a21140bc818908fa39520c2c4c107f61a2a0b1c07506ee4dac87b8257013a02cc2d6814b023e5ce41e6910d0e921dac0908695250104a64e889cd13965dd44ea40b380ea0ddc9b590f704ae001c05980bb8296047c78f938c816702cc03a83772e720274003874901764e2c369845d176102ee03a936b027e4dcc87b874904920ddc04e80b304ae244c2ac8c670e96441421680cf04b208bc05d867511120bfc2c68279139502ee03a90f704ae4dcc124891301664dac88280cf04b20ddcb9c8007027e1d2404e855918ce10642168357024a050c8f78059024a117486f874b045e19d444480bb0252163c611412989822d4c5ef8335189502ee2d28279158502ce03a837726d643dc12b825904925ce49b987490166052c2da811f221a18249c586748167001c3a480bb01664adc29440b380ea4dac2ab937321ee0924882809d04ae))) (q (ReplayFast.packedGroup 6 0xb7205bc66b00ea00240a285b506f605a400383ef016e0e1cb8f8f8513a6002c2aa40b7871a00240a2801f005a19941bd83790e7a00fc37586ed0bae12b407482dd1f7e112c50582d080eb174401fc009007e4dcc1bb92232e7202b4034c19b0a8612b42e1405f81ce569a022c125075900fe0048007007e1b22021c0452c5500fe01f805f000e0fbc00487490ce619a433780590086123c034838700ea1ac4079842d0b32106c20c8d4b251e135c0549511011602dc0ab94d710ca42f42e28aaa82af17146a940f3807e01d43588749251e5a9a05bcd2f1a521b2c69b4075801200fc247800700be01a41c380430cde19cc02c866907de1d2403a84190896051499a928f07225a7c1598371031a022c05b8d751ace1b2c6b640b7816e0314bb98864816f31b4638408ba10e424423f8eba80eb0e1cb678cf080d3007c018803314921a9c1da81f509560b44b7980d318dd010e00386731f0a0e1c35386171159010630186392722188201fc08b001200cc02f8a49053a09dc00383ef048e010c2cc843f00ea017c0458a490012010c01f8599048e001c1f78069008216c42cb909280d30a8c2e28cef176a087c5474041803e10fc3a4800707de106c52480b70eba4ab42b0841900660a7413b828d20b24234843804105620acc1c690691d763d9c01d80f7079e10b45248033053a10fc00383ef04ee4164020822f0c4e219c44682b31d761064843806908fe1c1c1074041896206941c1828d2046085c9ad84d109963cac84880f30082028416f815680d3001c1f7803314920a7413b9059003e10fc3a480b70eba4ab41b8842d00d205bc11783232a5e4aa45a5416fa0464d6c26884cb1e56424416f850d16cd04a669792bd18c1010e00496cf048e022c019805f14920a7413b803f000e0fbc05b8671008601d68c18c270b8a31746918d1d27322da2021c129001203fc02f808b149200cc14e803f016e091c13b84b1000e10441f780432102415483d86830622139c24a884110861e643f593a300621d2414684650eba4bdc03a82b105660e348318eb11ec603dc9124075800e0a341ca901b042e4ebc15f906305be08f415a87bb06ca3c94758907d02ca06e407c8f7b00e5010e094803f2746001c1f782470252017c0458a49001200cc14e803f016e5b3c13b874908ca1d7497b804311ee2f9403a838d0a9a3d9a03ac00707de002407f829d072a07b405491c9036e15e491c404394925b3c019829d000e0fbc21a84370546010c117830528460c8a021c423084a03fc0d28007008643548e484d4808700c4019828d00ea0c9475d8165008656347d48ff1030a05ba151c3412aba560a034cd2d1a4e34d462f8b6b0c0a01a2094c00707de0024b6780330116017c524829d048e09dc01f80b70ce212c401882a505ba0e3c11782b105660a9c151875d243a0cdc18f8c2719521f44c5091b102ca125c0944337a10241e482a907b20c640f434186370676324a151c1690b620a8a18fc3ef0ac25c2c3008621060a23dc8438cb921190c16433888d086a142c609832316b2303a152c4a30115091e004808b00be292401f8007070e3e1433882a5085a166412342a5800e002402f808b14920e1c7c290510ce2297401f96cf055210d4123429d84a22d92123c2a914ba491ca6b8865217a1714618984d2bda3222107c5c509e500fe04586650012001c02f8a49070e0fbc33580591f0a00fc07f841908d25d0cb67857f0b5e09dc6a583f320fe10d4697403f800e002402f808b14920e1c3358f8500b20fbc3a4820f0b32106c20e935b2182132c13b864d007e15fc2d783f3211e14346ac403f8cd600fa107c613003e00b401984a307a5022e004805f011603fc20c96cf048e001c15280b70ce2115c1078cf322c6337c5e1860729ea5de49f8420f94ba4144923829d10ca42f41078cf2854b109401993590d3a19d435682f1274a4dda123c4250832001c1f7846908ce19ac293857f0b5e016412383871f0a3434847424780661a7403386ad05a2038c2f7420fabda2f0a0acc2a9050a26f42c282a48117056402f80090e92022c05b8671041e112c0a28e272d65083e10782dd2e72091a16ec73f25a1091e004805f02b2022c05b867124c102de003838707de3e1433a87b712ca16e42ca9092811719ac30980b70cca112c04582a72669090e1218005048d083e293805f041e19ac338800908365b3c2138159000e0fbc16e973904a2389c39c846b060a165c2d8816120a223dc84943058a4e106c25485e522da2a1c15b8a8d0372105420942dd841e19c40ac9260841f002420d842902b2017c00383871f0a0fbc29380b70f6e421c848908108ee1e020acc03300be002430b84ad26b21a7403386ad05a2038c0738543085617bc0ac91370895056602f8617095a1a743568067218e00249ac86750117007c018802d016e022c2db8452816f149cb6780070cca016405b865f055a16e40b040b78e721d8c1c785af02b1017e003800900be03fc05b96592446106422090750846108205bc009000e1b24004805f01fe00cc20c84252d9e083c182867300663f04bc48007070e3e140198fc10846106400f84fb07de4d9402c816320f6415419b84692cea1c0494880b7063e41f47929063096e0b745b1430591223e5c1b5420f80be00cc9e0800907ee1134212801f01fe) (q (ReplayFast.packedGroup 6 0x182c3a4873f0e724c540a14187889e5e844b983b4805b00b4228971882b30564c204185806a12b432e40f5a83e03d20bec601031105e606591492b5105be301863a82cf13fc88a41598e765c5a033c06700e717540044067800e0e1c033807302b248a400396590809056654e8073800e0e1c0338009283e14dc0ac86ab0bc6129c58291e502c62acc039937525663204216857d072600bc11781890ed2180445088670c46464a0b1c537028a5ff20acc7670012403455b4157af6e1e120aac53700121d7c308913f06f20dec085412998ca171462f40ff8b96316a033d37300ce03fa00bd32f0336005c3a041158d56451a07fd271000e1d249268a7a81fb59d429240f585ce44fa04ec9eb013a2a2a079d5011fe612147fc40e7b07e1c2206dd6eb271a077c1e440bb8c2a08b205bc3c730aa0fd2059d6eb037502be6868163213902863478e2080e75c64039409593e2240c4fb408f811e05f40b88f3c811f3d3c0b68f7881173b5c10385fe80fb061c0bc8f7880eb288c22c8a3880e714ec2ae405d8aaa17f424b40599fd2100483240458c222b5c9ef86a2807f2eec1ea8bce807b111c8e2400baab2136a004c009001600f43a4938b29d65aba01ec74900164adc004874900164e2c01f825904a201d405d96ef04ae001c022867307de0e1c7c2803d028a5b3c1c896891dda0dc40c6813b13b6290452289b12de228fa022c669001500fe00383ef00121d24005938b070e0e3c99a873f0e7253ac95b93650ce608a47c28075007b112c02c85b50f82062a005c00b06ee43dc12480092e721b940058069001100c6011818302a9008e7fb8ffd08f639d2005c009007e00c4911963b026200ac00c809312e25034c2180db019a01f4003838707de0114237800b007a19c4a19928108a203cc02e829d02ba1f44011405d81b20334015832b0d7608bc94a80e70bfa155201ed40d0dee0fbc7c287b7016623ba018c07d008a00fc0048749015e19c4a198771274600c471383910d761ce4251913505ba17e49574031800e011403e80af0ce200fca198131001205140798543274600c42eb816700660fbc01e973904a20a7439c86cd089611ac02e802d05ba12442548445056e2a34261807303721052039c9fb13f257dc500405d892e17f40f480b6807b001c022807d015e19c401f94330e921dc40988009028a03cc01885430bae059c208801f00661bdc1c383ef0be206941c1828d05aa1aec25884a30ba6170c23981b70366023c01e82b5055a4344159800b01d601cc02e808b014207c404a8fd081431f3440583b0812b0be47ee8fd9278a3faa02ecfa9212241647f8805d1dba40ec0e3916e80e7159c76e8073011602542498823108e43bc0b882f8812b05c47f5408b9f463e4c7bc84bf0d063b9c5ae4073812a3fc201ed43308e619c435d802d0dee17c40d2828d092e00f41c782b1054e0cb41e5811501d100f625886f70e7a0e3409481ed007a407c80e847f1cf900f6045803d1d363ad47358eb71c2e0c4434180fd24bd00f601e80f501da3c3201ec03d00e61e543cb88230f463b7c05090b11cb503ce079844901fd04ee75f8e728253132c47840ff8552297492382851d7a414205bc6f70fa223dc059cfa902ea3aea057c033008a01f437b8009000e0e1c1f7803f0be23e143db867512ca016405782d501664164094859b0ba216d484940af84b20e3c39c873f20460e540d28d770d6e11ac16b82ab1d7606dc0dc90431f963fc40e2818329c102560b881831f523aec8e480b680fb011400480af250201f491180950d2650c203ec00900fa0e440a2803f015e0e3c12c92810d56112ca1982492e72011430b82f1039d03ce1548a5d20a210d40ac40af80fa0e3c12c80ae81cf23ac47988e52eea238205bd6eb032206f203ec0750012011439e94312446007c1bc873f007e02dc1288259071a096c25680e70fd20bc4225807c81cf011426280b780ea0024022873d2862488c00f8379266a02dc55f867104b60bc422584ad00f902de00480450e7a50c491180af04d61aa420d869d016b13f43c740af8cea011601f8009000e01d4335804506ee599c87b936b2e720fc4bc78baf015e0e1c36980d30f8216d48708589024a28ea057c009008a01a69b9806780d2488a022c00900ce0e440a280752e720e3c1f880bb000e19ac15985b5015e0e1c0229715244502be1f78f850aaa274a022c02d001200fc00383ef00ce01d4b9c838f07e202ec15882b30cd60e440a287c10b6a011410081fb0e92095c09d8249162a01648658a49042209e2033c73f0012019cb8b922280cf007c335866506f60de439e8739000e01d400480b501fe106432786472d9e1f042da80e72372292403380b70d5a4f7c1c682b301a6084405740e787de0e1c7c28c4718963b6c62740b786f21cf439c91b900ce1ab416896f301a6002c21d40b586f601d40b4802d0cd6199439e8739000e00fc00480b71c4e0e541598825016a0e1c9308ab30b6a261205ac6bd072a08bc1bd8169003e00b402c83ef0dd61bb412d893503823ce49bd89bd068e02d4229857d01ce26c452189eb148a0cd432c40e7942a1f5205bc37b00ea05a4003866b0cca016439e873907de00240a287c10b6a02dc32f82ad01ce0e1c7c290851d72155423f847b1482272c521879f1489039e524844b095a) (ReplayFast.packedGroup 6 0x672106c50f085d07d62708d8283e31d1c99441ef887210cc642406f8406516a032d38700de01940f6d66f07420ef20f4caf5039f171c5774155ad6e2e2a032c15500ca0e1c99f81cf0baa2ee20e7c387015a080c0cd81bd07b24e6c8d141c7a6422bd2032c06500de07168cf83a9073e26ca0e1c20503c106e61e8929880cb479c3378064836330b42cf8bf080cb01940aa806f037206c4037806502aa3b4c0dcc57d0a6e4dd42e99385225658fc90989bb034205220d8cbfb0b3e2f8a032cab700de01940d88ba5074228320d8d1c100cb19943b385d500de05542e887650a6e57144538791037201942169371031e2fdc1d396370342052402381b111ee12ec38341b1ab8a229c3c881570a1206c438641b98ba230045f18bff0d7e0d6c5fc4065ab8a229c3c88839114221ecb3885cf00ca32c425a8a9480cb019428487d909162b3422c8ab883630cbc98f4189ac6a2e5a05ac4a7016a09ea0c3c28520a211649234163894e09ec3c7835509e22d5a0abc06f281d0556354933e828f0e94345414380123b842e6814080df001c037414195e20e945e840f5a40e03d209fc0090e924a12085d5892ace5c2207ac22125f5038637886ef01d1030e0038072817700248b940af80120cf48b9407986de5e12039c0092b1201be03783a52e0d01be00491b480cf0f9437a404b80120a1caa097f880872934527402184ba0e3a00bcc230eae3102004c0210cd60084004875f00860ddc9b9874900de012c2018141002e381c12480bb0455012e033802100121d7c03780730baa012a039c04306ee4dcc0108079145501be9b580438012178c010866b0012019c039804300d3608460a404380e6030ca0f804300e601a412897391c4e515c1bc8163015e4a82034c0731ed21d2429b80210ebe01bc114941f008601cc09f814702c601a44b480af93163b2a037c155004101a60108ca70ebe1d2446e874104924882021c6650041008e0118231137d008601080088047028420080f28043178c02180e126d643dc12b824906ee5ce49b986710042001c3a480092d7619cc8748759274604f415882b30afa01a48868c97266e047c0d88c6728f2175440d90050c0249ac87b822f00de2f74011862110ca21b44388861015e046441389ed0b921152057cc89015e1afc6434023841607bc6488c8f0d7e008a037d0f7045e01bc310886d10de219c43088210fea2234455820b01ea050c08c810a8287209c35f8988821703cc85784ff16e6032c5b840f580461004384406f841607bc0118c3700de172456586bf159101be55e8d47145a01bc5b740e18086002401080e121d20dbc51040e18086002487480e100e616c2070c04300121d6487480690ce21d24a0f80f50aa6042c124838d01c1042ea0f8021071e262c77740f5a30a0082057cc83190e1d5c02040a1a0e202762648e6280eb0f2c26b406992120082021c04320ea0082021c67526a2008602183772e7243dc01082490dca008403480438012010c010800700ea0944b9c848f0e7e1ce41bc846b03220adc9ad82f5068a325c1f693dd2e1d01d6021874901ea17540338cf100ea17540108f55265501d62ea802100ce16dcbc28cf0808700242f180090e924e2c03a80730086019c49880ae80eb01cc021802100ce0a341c1861d0ce20964354841f0c160914c15857f0b6e312c1ca838f2e6a149c0a180552d0e107488781892f1e1ce480082d91aee2fcc23582eb088a028478590ad0386090c7dc8ecf0fae05d40769196808700843a49335028a5b3c2ba89650ab60024124825104ae0e44186809d027a113c0c3857d00861ce42ea8ec50be6055c68286bd028a5b3cb4f93a7085a4cd41178075018a219c446810b1806171c616410b9df21c1c2868bfa80eb30dc085817300ea1c1a085c50910a9008600480210baa2a6a010c02121ee095c12c824906ee5ce49b581b9021619cc9fa41b980ce581453a410b86ee4dcc3a4813f12260b9c3a0875900110386bfe95b90e810086010800880831164020402181c22a6c070802100ce14d2070c5db004102be225813d0afe16bc29380ae813b1cec30b942e80430274003874902160384338867321d21d642ea820b0b62008429b8bf7137600cc27a947903220e343b886bb08d60adc2f4844482170274070867121d217542d893710bd25eac90940e180ce038207ac6712d690276085809d06f603d40a5804702d2019c00385d5041624c42d98125055d042e07a809d1c4e08342ea810b126219d2085c0670a8103d604e837b06f21cfc0854075911a223c43388370c4e01d4245409d813a23ec04e80f511da19d207ac259083e5cec1c9409d80ce027409f814701ea1d64070c5d5154d027604e853707560e4c9b88257089d027603380070ce209643378245083e0e4c2ab85d50416312c070852717e642b48528fff1576027422c8988835b06b4beb800083230a2c36b832883170fb464b41578d22055a0a1c4ab0dde1a72033c00700ce4d541c3406780ce001c1c3982b083e050c21f896f000e019c1c3841f0286111c12c860f242d050e033825921ee050a0c4c60b0d5260ac3a4896f071e106c20e87390be5050e0338259000e0e1c20f982b140a019c12c8007070e107c0049687221e050c1c98055200225cc16886f126b1050e003838700ce096420f9687221e))))) (q (q (q (ReplayFast.packedGroup 6 0x552a03bc07701c2020a03bc0c100ee5904b364077810601dc43480e526ae1f7c08a83d10afa462c8e695690199039603b811501ca06248c5861d239a316445985a50b3e26e2072c0770e8e020c48088f9038a059c0fc810101ca1022080c08300ee1d1c48081c5102e23e40804167810601dc3a38901038a205c47c8101081501de041807701c31f7c2be935707a217540b34077810603840fc81ff038a2e6c2ce80770d62577c1af83d11742059e9ec818880ef020c07081ff03f2059c0ca807682cf462c2ce91cd02ce31640c44167810603845cd81c503fe07e407284090203179c4bd40e58bce3d1a070c0830c3a059c0d880e1036a0404205828101ca266477541b5810606c40708167085a06248c5859d28ba2284433861f0c025174453879127b209ec1e886bd11b10386b2788f901c106c60b3842d036a06248e6859d2bdd059e0d8808303861aacb8c80e103121d342ce8769114e1e448c581c7080e0cbc0b3870c838f020c0e186ab2e3203840c483d10b3a4f62070c6ab0816447407041c3838606c69a981b0838706d40c4918b0b3a1d34a2e889f217a47349c786c107a255d20dac40b07ce103c0e285e7045106c60e385c515c1057e1f183eb07d22e7c3c240e187ce057c05480e1177d057e0af81c0802307fc0fc86b901620d44acf9451058a03a42509743002225dc524957883574744a2841958e761aac253935f036a439c26b407784f6367403b415f837a047cb86945882031aac88e984102020f840af80d512c5057e1f098410d5625b40f0981882034e2c399840907920d8c0ca86ab223a61040f0981918ed031e10e88ca81071d9c06380c301061d9c0804083818e020c2ea94a8818f001c063815f30023814b27810f0e72075c6bd85e712a1038635580e13031058e2e48b8a82bf057c0418c310b9229da063c15f0182031c0af8147153a1d1c8608147153a030404181890ece06ac8e68163218a1724946823b14b5058e2f181628357129c2f189bb1ed1058e3a896690742271a0afc0830199050e52d811b8b9a2e1a066c5d50311031e2cf85a28107055c1228147018e020ca0f80fd0c3a045443483f9076e033493d88b2819b1874004874d2506090c86280cd0fe2614207ed1030ba625b40d5408381060912066d45d114e1e44450887b0e9a43143608d0707ba1c1c14d983e81072a740a380c701061dcc066861d01fa17440e140fd8012051c07e8c110d72576c8c54083828e1dcc06380cd153a129c92d86ab285a1dc404191030e5e058c865827a819b1ac49a995df0ee207541ef87310e6658cc8ac820d2baa19a427e833e818f051c0638387094e03342bb97ff085a15f4a2e90bf11421af443387e304f5033606387670286031c3b987672b4617145db85d104b6160c17f93d8818f001c0e2811b018e051c30e80cd02be2a740d88243828e1ae4a2e88a725061e4c455415f8c3a051c063811b019a1d9c2538a9d2ffe15f485f86bd02be09ea066c0090ee660f4066870b2662462c12183d12ad2304208dc11b0012031c30e8277153a09640d8c57d2ffe4e1445981b1092210b42cf937f18550966063945d114209649464277854e051a08dc009018e187408d824328ba228444f90bd01fa09645a794d316a1096643d886704b22e4c5c8865316fd03f6a2e88a10e9a304493c90c501fa08ec5c342438ba2090cb0588b28237031c0a384a704f2174430e81c3023649e20e1c78d1165046e004945d114203f45c383a1240903f643385cd14b6237ca6340c78c3a1d9c0a380c7070e03f400482ae81fb031c1c3814713161d9c30e80fd02032edc3b385c9150103f625386b10a3e23f48a387c2818f051c83a81c50386051c35887730ece18740639331268a19a48d796c9054a0402063c1c301fa051c83a928d153a14dc941811b2ffa1244334861d018e09dc450945d0b3e30acafb8c2884ef219c43d82770476508c9c98c3c84ef2e3cae38b9081fb0d7c0a386b10ee6147c13b866901fa2d5c24f96c92bbd070e0a388f9053a070c30e8767055f129c448867a8387051c3b9835f03860a9e2538a9d04f35ffc0be857d2b75070e47c827904ee175c0e186df118d0a9628f95aa81af509414e407b8a6e01ec88a40838d7250b43b887330e5e020a066c6b90ee21cbc86184a719024d7c2e980b504f601dc01780d723a20334865429d8d72129c92687310e5e170c13d81dd0dbe07848ac9170852f1ae4253924d28b2505c39780ab0d460b143d742798dba505428f938b26721ccc39781c30dbe020c992934282fb14dc2538577190210b4017817d0c3d09de28f85d7284a1ac446d872316ae127c494408385964cf404193b112d9070e0fe81c284d7014c93e814884430d7c99882210efe25e2123c373178d08f69449786842f0df410b4147848e051c11e8aef048e08f43b385cf1dc1096e6738b8884b31b0c59d94c684af56dc94c42518c065882124ca09142e10c44fb409595a60252123c23d048b001c0e2423d801208f48df89c284870e842c88b88847b0e8452d822d8b9e2e12115c10d0a5508a61ae834b136a03a2110d4150d664ce4292851d12f617ec9a1421f8ab644ac3d2855883df18740f742178c321c6a108c00925d9035e00d80d683eb0a5c0fa420f8012403a067c539019d03360669168833b04fc93a40d781ae) (q (ReplayFast.packedGroup 6 0x9f411280b680270074be2400589d218dc28894890026001490d845e85cb12242409082847f312c0088c3684672b7411997d3199e2cf2119cb2d2fa62dea041c083199e2b920b2c165119a0cfa0b2c2e502ca0c92097c6b9025d05960b28be728661db446b418d93820e74576416597e20b944e08007073a249c4958aed0cd619c45f6813d17d62fd40b293f107a24cc40c6944c82cb1b1c3018757116e22e445d886710ea1e449c994f50c761c241c28233047e116c0b288990a661f6a19fc2e5064b001c5c142e59f5a002425c8aec84f7078c4a2426584ba1b320e1c145230906e678597fb091211f474041978b1e2e8a0c6cb8304762d0a0bec10930b10596183828f29ed03860f280e12386023a072c1c1037a047c64640e1810e0214068801b02c9037e2b1832481af01dc1c340938126026426b4079a07a0a647584075843a09a40049526809301d462780490baa30ba024c0c3172a000c2638bc906e6311c5a982bb0c0a0d142e28c150a6e01241328803065e204c0dc840c80eb251c3b98079182a01d462586b10b8a30bc00185d30bae080c28f84c7125231dc8cd85ba80eb000c03a4079800621a4625807596a6131c00bc0df1791000e355817d3042129c0018c4b1122310435585d101ae23f403a8c23002e4d6c5a9842d00f203045ca8c15179214c49b28c390682180c3c48864800703942ea8703000629d407284a70d56251c3b8872f0bae174c0cb80e082fb451c60a40e5985e171408a8c1480f7070cac340758ba2308c2ea8c4f094e1aac28f80d711fa135c5ab8b5300a257ac08288e70a4a15f45f986bd08b2159428a8c1510ca445c61c83452725000e35585cd0b9230546178bf30e8e129c2ea85d10ba6308c0018c4108b201d495b8c4a80eb310462787030f521e3c3058c388007172461785cd182a175c25386ab128e000c56b90cb079601d4072911700f602ac02240e58d56069430889470b9a30549ae84a70baa14dc13d8c3915ae313c35e85d705ca03941e58075116e01ec055886702f9037e623818d067e305415d86c101be1244344887f11760b9219fc6c105b2173453a835b067e2e520c6c2bb0d822fcc61795a10d822234445887b217a4e7206fc5370b860b940c688b7102221ec06f83be86c7066c1aec7710e660f321adc35b000e2f7a1adc00910990d1611d8237172a002457f434184764b3a19fc68116a6175462782e5116e21ec408833f182a172c60283451792131c1a0434590f60aec5d48341a6a230e219fc6810a6e0cfc5e4980d0576063434484910b850cfe03c833f17e50b962e8891d0ee90126024915526e213448a34049a28e01e435a80490d561ae461c8bc9188e2d4c30282e5000e2e5411d8341037e04c43de434184760dcc302818d0a6e6034401881285cb01e43588c4b0d722d4c0248bc917be0cd413280bb1729099629b826480f30b94101807912a50b961728345037a0d041a3c5bf09a90d0617281c1028a0d142ab8340868b5d0417291470d6a1aac35c8c39188e131c5a9860517920d1c2fe83452ab207021a3c55f1f0604c44718b94868b274c3a385fd068a04c40a28b9504761ef4302924d188d0d167e1855d18f63ce2172c0b116a6026c8a386b50d5630e462384c717920aec172807917290d068968952867f5074bcb89d31f8614dc2ae978f0ab2066ca0e85f90bee60140de91c9046109963a3837325d6493461c8c4704761814b8088030fe5013e02791fb04c90cde1e1838086630cdc4d28339066226ba19dc0dd2e050cde199833113d10cb68f98b00865713e423a43299d6611f475b432588c244c2191c0092c9202dc193933a863f163c1424311816e0c7499d43058e56038c182430d801242da182c10f06d90bfe415978d22610be612c847085e3044c8a141a7835a39e423b81a71f8a069c7828f4c858b0b1466542eba3be456a0bcc769114e1e440bc42dd8eaa0b7216fd15909ad0b76af697792bc10b5e21690aa85ab5d745c842d18b8e2c62165c0a105360a848c6427984f20a4414f8e68858b0a4436242bfa2b2595a157c6c71add0a9e4b984d6854b2ddc2e28b6c853b60c433c427784ee399c0ba8f7685031c7494040bf84b602fa13ccfcd0532399a13bc1710306391205fc0bf1e2a39da12dc29b05220a7c7454259831e212a122c6ab01aa128428c8b56808308ec02041c7838e535a121c6c1196e1dda114c433103a2cca0d8c86510ce42f444681b0838f071c436420d8a125b0a0fcc23b289907b643b88751176223c0d841b5836a2d620ebc04f0029071e429854e83631b1c0d841c3a352535a0dad6930f6506c690893f083574094813847f231906662869780816b1aac05a41979daa0f2a0cac11301d214741b4416790ce1b0c56294c682031ccc86040e5ae2e260a070c6ab09ae1a7496e80a91b39033e0cb83cc819b1d1c35585371fca129c9a7935f03320b9c13d877d0be5030635590c926c101de0038011810601dc00891a306a20712008c1ed00ee07141a880830c3a02c4a2881cd012e08741178253019a062400880c10afa033c4b540c18e9a1da486288a1239a219c313842d28b1004630e808300ee071406681890e9a0d440e6822f28a2025c2ce80c1218a00448e640cd86a20734a28821d012e1ae4c0091472662103c00896e0818302c40de83510356) (ReplayFast.packedGroup 6 0x1cc0e2c00703890db6434800e81cf1b04073436b8766566c5ac436980122e520ecd0ed0f720762093d78f18f6049a1a3d3f12ef21eca19dc00915e90cd657e800917250c9e5e883a315e10c9685d8aec863301dc40243138312313a185cb97073a2c0205cc50701710bc65f0839907462e5c0048b0085d32f3c1cc83a3170a002457740fd971200245794017801e1d1c2e485c700e6057c6028c3921820122001c9470b9e301400180fd002d0b262e782698e1630120efcfb502ea05c476387b91ff507160e296ed15fd057e53a83a10752296c0048a4a82bb1734604413595aa0e7459b4129826a04cc5c3410b837a0f64083815c81f307144e940f782da38da039c07312a503b68e480e4809b013408f81b702910386019801f04d101fe076812902be077c03f832d2082038475c810b01ee03e4833410b83be03b403f832d0252038475c8fef0306042a070c1df01da01fc1968129231e3fbc0708992821701fc4c940f781ee0c1c92893031f4e48d47e4407f80fe057c5f780f982160a041b3928105e61b3203fc047245a03e40af807f231e0b247ea82f11f190b2614a830a81f304a40af80f917de463c65240f9a3b60e8c076812902be077c4de904105323ae2076c129267643dc9b5953b26e60874029811f006a03b452882e92e4e0d9c38b96a481db4dac87b805302520ddc0af8bb303be0b24833903906260c645758b01194a0f5c8c792512e0a3ab47ce81750fc203e4076907724323c8a18cc1290592057c9b58bef231e01fc652830b9fc63e74178c171137d0b269b583b7070604a40af81df05920bc41858aeb17de0a54084807f021a3f547c6904f263605c45f08923123e206442d880b09c642fc1d7430b82be04a4178923320810bc69b583fb194a41048c79251052a15544c942c982524dac1bb81df05920a54575833b19490b269b590f700a604a40af904107f6057c575917517dd0aee6268c430d7e312214dc5cd15e104a60ef93d707de04a487b829726d6014c1bb815f22ea0cec937812517de264a14bc697062104a60ef93d7010e057c094831d17de4b12094c1df07ea1be4094415f83be0a6c9eb97db064e0a5c1fa801d22ea057a14dc10b05e21b34178810b06160a6cb2481df15ce0c648108ad5226a1d6c2b1828721260b2415d979316610c6614d81df065a0c64b24967e8633042c3e5828685e30bc4085429b82160c2c14d82a1053e0bc480c430b8f96550a14dc29b0f960a1c144801d25550a6e756829b1d0a0bc63e59540852f0fbc8a790f683bf43a4085415f83be04a60ea81250203478c4d940c790c655e2058d3f126821c22054d35101524a04b8c85e70bd2031c05881ff01d2019c33b40c78bd2179cb8c924f125204a4af98ba0816302a49ad97190162031c2f3840f2e32493c178836912f62eaa054c0a90b7a02a439b911f0bce001c29b8b9b1dc902a6080911f0152057c089834682bf57e4080d7170bce04042f385e92e2e25ec35880e90dea4d4433b41018eb23b92063c833039a1ae4ba194cf2ae20c642f48c7281634d4413180b10d725d0c14b8101249e127c2f4815f12fa031c17e42d9881e102c18e836885af1d3c19242bb8d8e1b04597423789fa1e0cb64415d899e05749bd4213914a2e743fb414b829a052c02990f6828317f433990e4824705340a481230ab103fe39e87390aae3d12060c5710ad23f9a04dc75925921e12034c50d05ad01163a1881a801f48a407f814105b22a74060836d070a0aec53e833500d2055400496c706ce0c2c9528237258e003c8eb83710d56129c45f804506d60fbc1ea901080d30e141cd839700d25b1c04d86712549026e1c283972d8e0e6c03481410476003c3358370801f05041c282bb14fa0cd454e922905b203041b693930c06003c433821323ae223404d86ab094e3dbc38642bba4520e1415d96c72bea0e94034438581fe314215dc00902aa48a4358839b05750dc660785c518510dbea6c890a81ff48a49a880ff00ee4a92008c011004903fe07f800702a903fe07f830b8e8a494c91440ff81fe4a9215dd28100d103fe07f8a9d250233c40a082d90091095e1b9823b28460aec1858865065e203cbfa84088253179c3c285e90dcd03fe0a0823b05b22a7407f8cf101821aac32882572bb103fe07f9783245103fe0a0823b05b22a740568129178603fc12bd42305760c2c432832f101e095a094ca9d02820b64056823b0d6204a48eb942310de201c1b78371181e19acb6343718b8a34e41c58137133a19ac517436f94fa050411d833306160db2094c1410d622a7416c80ad23ae050411d939310ca203c1b7812906e60aec185934107750dbe0a0823b2726219443c83b306db2ef42e28bc0854b0ccc963414186da0504152807700d10a966769387254905069148141054a17141b68c1482830a942e2836d2b4600240a042a586da0a9435c935b176d0a961b68b5b054a030c1cd8b3886db0db467640c1818202b21b6c7d324510dae60b85c5186103fe1b580ff18ad0dae2e28c5486cb160489e435b8b86523c2a243418e8a4302073d38f11761e44ab2962f01ce4c120c2c1a103090b4659282d1164a17143858b20867f1e1c22584d12e250ca6318844a864b1d4c62741fd83fa5b8c20442e58a7e0b94194431186ee0c4213ec4ef223108962ab970c816f))) (q (ReplayFast.packedGroup 6 0x3ebc7fa81711399068606190e90cce4e9438180090ee6425417f90470342427c36d82370e2e41f41fd906c834313a418a86370daa220c41691bb25b1067e4e48671033d05fe57a839d1391039e03b8c2f126e19ac0738c29185a180c9c98865101e06dc5a4933106a251341e88c3121d236042be8bc117d21ef494c81a1057229aca288bfb139205fc96141b780ee30bc3358c2901ce30b49c9886d1076219443c8603126e5134618875921d236042be8bc117d20ecc3de8c2b034229ac40b97831dca2fec2f584332b7a30620d0c1331391039e03b8673185d035e1fc80d7185e30ac1c1861d30a208e457a866b0ce64cc46148c2d07a21d4c073419f873a2bd204ed433013a269c89a875b1dfe4c4478d409da86600243b5809d033e0684809901708f617f480a8fcf23b2060c05f8992834350cc00485f70142068481b82991326060c0bf81751fc23d7caab8f9a8343193caa0419f8ed602742fb8eaa813b50cc004809d034239ec0cf93a2835f0bc44ea41a180121d24242901303420af4aa0838d20663d7414c817f13250686004819f8cc627d20c2c1b70ee20bd413782d8830316a4007417ba70e20120acc0091325048e091855e825b10cc106412b81264fc2081c12b066d020e3b380828023004465d40fb80122c2207cc92d081d03ae035934c81c3015c3da40ab8cda04f2052c25506820192051cbeb01330264146818c813305943378aec812f151c00740938c061b1c45b88b91176219c43a879129ae53d423b8706812315640074015a3c600545c0405b80b62d4a041c07700e50206216894880a31b1c12896930e0d00ee18c8156806b516429b9371009a4d7a016c073000e00961b880f8800b0014358935b013200d4253802d0af601d407095fd004900d600286b1013200d42df87710e66443201ac09926ca0014358935b01c2451c012c6b1004a55e426940258d6255e40eb84d8800b592c0024019afa22b7c56a823b15ed00561d192c4800b1ac40028015000a006401a80250a46038c13e803a80331ac400c4025806a4564002802d004a1ac49ad95f501060f7c685403581321ac4002836309ae2d5c08280350e461e0c04140358d62135c2698051000a0264016836316ae041439180350c920d6c0d08635025a040c075842d159e00949ad87030ee20244523808110d20542040c0811b9206bc6db40818102608c6f88de71bba36b46e08d8f09ca0a4c23f817b0a2262fa040c0811bb6378c6c582db08fe630a040c28f042a0c1c13a91bb0ff60d0c0408dbf1b1a37a46f581e7116102466ea8d891b9e37440fa8dcc81071dc439983c6805b1ac425381590cc209c43508185033e1b7c0f0915909d5006600c941f005900ee0cf836124a900d635884d72cee2d5a012c669004a0264358803b09ae00d4b3b8b570ee21cc4a014035806a01862ea800e806b1ac4012803b09a617a426b8051012602643a3941d0a6e179c21e8acf0b860d340d08723006a1df411382b680b70d1461c403b8a3e0db2012c0050d6200562df835c800b001425386b10b7e127c04b935b013257d43b887332c1e0f2478f82cd22b20054b2687830e460d34685401590d21ac49ad8005094e02642df87710e66583c1668f1f0a92127cafa84a30e663c7c1e48945002a236c9c640158e66583c00e82cd012e4564913866908a2595caf589631a1500163588771012e026435884b10e621d243a387330e5a49542e194030342001426b84d90a3e146c291915930b6228c4a88d9d06060fa4b7b8561002a1c0c146866921b200946e78df31be237746f7821506de5222012c0251bca367c6f18dcd12161e840514025804a00ec5878da08077085401d87db0ff252248c08da4807720fc3d1890b0146368a012cdd91ba6374427494ca802b1cbc3a187490cf656b42b580151b5206046eb40158466020c01240058e62170c1e281a12806495439687330e8e1d2404b8099159e618401d851f0a36148c00a9159099a228c4a88d9d003e00dc1f496f7041215842068bb32aaa00146e58dc31b8236ec6e298691b790016381828d2aaa016c0308ded1be6363c6ee8def08f605ec002406180c237dc6ca8e011bfe378c0e4817b0122139c1dc406181f602940308d8907b6374a052cd931bfa37ec6fa8de102f613a404881c90771018607d80611c060f6c6cd406180c261a42748de51bbe0244109405b9b5a36e46d88da91b6661a46d5403b8e62500c3a387490b860684c308099159e0f143a180970d621c0c2588b5709a6034c075810502060294391812d01561a0444882cf006a104433d828d00760984133805b19b236b46da8daf1b6e36cc23f83090122137c0e4920284cf36646c78d911b2e365404884df00c2084a130c7950f3a208c3ff84991be222946fc403b9b4e361c6e38dc91b8a00ec2808261093102ae3a3984905a50266358809924b64d94a36877104ce615c15f830105f602ac1618d9d22b21c8a15fc0990d621dc49b2946d04ce21a492d82bf05860bb416f42bfb0ae1ccc13386b105fa0f1c055892f0e46147c00740998d6216fc24f80990ee21cccc2b8f1f07920f344a280ab0a460b1a04cc4a3093e16fc04c86b1005e006c1bf8ae31e3e0f344a28349058602ac18082bf00364d9406342c78d620bf41809657058e2e9a1b4c9d3038b01cc1b481c486e3) (q (ReplayFast.packedGroup 6 0x4ddc3e58b13005230ec301838301be44d439a87390f7a06e45e582b1232a103c204823d048a07541ef894280ab44d439b90e90232015461887df0ab2477208cc70302ca00a489a81192c3e05240b991350e6e02442ac87df26a2479a0b9c737184e1f7c2ac917e82db1734606414980521b1c38191350e961d0c30e812b1292010487183d1086a4cc49c28b4482331c0c01493770e8604648718c1b02560f4499881f9168d04669bb8671016b2bcc1ce89c680ab17c40484029a26a1cdc014809100aa19cc3e58af902e61f2c1ce89cc80ab1f2c02a86d10052451c007405580aa10b4014817301be44d43a587350f9643a49bb8671185204646b28d6917d614342e389f319ea02d46b141198232531ca318b7d0b8e02d45b04119823208ec5a6411990de201c436886110ca42f449f86fb02ca24ec60e8c43187e14348e997912d86216c08c4055885a00a489a874b0f9643a49bb80550ce619c405e933103ca0f440be81491aaa35441218abf1a9d052689a802900aa19cc0e1937721d21f2c05e933107a2052406f8737039206dc2868f750b0e164c0b641b7999a06dc5f341c99a8206dc6be41c38fa6149a0dbc5c523a622f443081b726ea349a0dbc1e50232156c65541198b0e04620becd451a7a35946b48beb23a6161c45e88610231052602a80bd266207541e883510ce219cc216802902e60e0c89a874b0e6e1f2c87493770e861ee426e870b25124ca498f822f02fa05240d9967282fb350c69e8d3f048635020a4ca9f0c4e219485e91d32bfd01569c387cb053900a60b98383226a1cdc3ef817d00521c2c9c3821e805306dc89a873702fa1fa42ac80550fbe05cc1c187cb26ee052401797b9038619c4589821f005207640e48c33169a08ec0dc8164839305f489a873703861f7c0b983830ce2087c07cd7410ab100a689a873702fa1fa40b983830fbe156402a8149005203e20e1d1350e6e05f42ac81b70f961d0c3688770836f44d439b817d0fbe05cc1c1866d2bea087a0c0c6730caa021c102840e82fb1f7c3e591e10f96303a0b9c0070f962e3a0b6c55b1a110226044817d081d04e6415813882ab10d44a44139aa86102206fc17302aa037c09c81371301037e0b9816d01bd05ce0b687df001d05b6098938082ab44d409887370ab644d439c813107222e1c2e6815481bf037c5334155a26a1ce41c88a5b0fbe055207fc66d2bea2e0c5c682291709037e89a873902620e4408d91350e7204c41c8812902722712063c25908d9030e4de831f20a1025e4e189cb137e2eb44d140218baa008201ccc3f08b23082011c3331681008600380c7001200844c9800f001224142e48a4b0b8e070c1744021818e030c0108663027a0024011800701e6143406f821100723b641b39035039500e601180c30042001c04b821101be031c331813d001203cc28680ff04b600e403883a302da2f5c2e48a61001e05140c082951c5900e60618021000e037c108825b018e198c09e8009004603cc04b81730072279400780c701860084331813d0a1a001c06f8211004606047a0833128da149a0c0c0c3018e0084331813d0a1a2a24b6140398a1a002419c8039119e149c2e285c9138a070c4c04173818e17142e489c5028a26020a5c435034103fe07f804281bf037c06140ff8012543c76c83051caa3dfc0c18993053e0a647c391011f1503ce57e80ab93a20e8c5ee40218046002401086788087010c14a82991c95010e72382a11f1100f608f93030366052a01cceab206e3e6c14c80388043008450d800e8043001c04b80c300120bfc05580230e920084108804323d6002405f8367288e528c1ca803d130d010e39e8211041600243a489931e720e3407f86330d6a010a010c0c3000e002417f80ab004600841b380f30b624e8c0b983930c1e470c2ab8527017e075c576417381861d643a4824f04be18ac3a0941f122503ce06181810155037e00480df041e43da063c0c7000e2f52063c33b07462722055d0e90185026e25e8b0e804708440114097818617b48744023813602bc007809b20ea030c33680af0896025c27f866721d202ac003943326b64e8c38e81270bf2008a04dc0c30cce002417f85d501861d6433680f3018e43a400380090e92026c00785510aae17b41058ef11e72264c05f8057033903ce061866721d207241bb80f3274617ac0b940f38392030c487936b012e13fc87480ab000e06dc95880f283c30c9c4e241c9812e13fc06190e90156001c0e4809b0bda008c2fc81d7a1d217b41058022836f030c87485ab0b5206da0e4c1c90186199c8748007274617ac2b9846f0b5616a4931820b1e72271204dc71722620c7404d41c98a8e17540dbd6bf018506a647a81ef086230320d0c13f1d4a0a64819413f852a235204bc1a9018619b433390e90156001c004813f274a17b40d085a90422025c07583271d8210c483a88f4812f030c87480ab027e06842d4866d000e025a0d0c211018602ac874813f0cce4e942f6800701e717540794097938a272c4df8435012d03ce2d880af041608c4c2980f282e71d2406093a2818f1d241bb90f7262a481c063413f8baa030c87485ed027e178c2d8413f818643a400494870cce0bfc33687590aa2155c77881731326072c02b813e812f030c874866701564e940d090950ac2116404b97a50bf2) (ReplayFast.packedGroup 6 0x11e5cb80438126561a005c02715be002c0398b810ce619ac3388335171e2e343018143008643a45cb81b10c3e10b4023404394b616b40b1400b94b6009c56f82b30086071403b803b028e05ec35a8acf0b9a2e1ca8284430015010e52d802715be0ad402a840f081203acbbd4027851a00540138a530caa103a013c28d064a0e741468015004e010c1018b8b004a01542be807101664a040508b85018e2e3440a84330c0a5b145c88abf0269031e14686630cda18bc09c8527039502861468015004e010c10180250e860e7440d8b7f26a22e341ce828d004a5e0c5c887432bea43045c982a50269010e0138043064a00943a18015004e103c05080c702260054207840b063a0e7448a827c818f01c4205926f073a0154a4e80b3171616ac2d6827f2b4a4a7cb868230816714342838b932bea2e12050c1050309010e0598f38804f0e74012801500aa296c05080271e7242ec03880430b5216ac04d8b8b03d638a2021d78b0815009e19280a1073a009400a805500e203fc87f8b8b004e16a404d80432b1a2e4c2868e3a8087009400a805501420e7403880ff21fe009c2d4809b2412199c14480df1c5a0d6414a8e30804f01c41ce8025002a626c5c480c7004e199c1ac8139171e11cc021845901ed03fe0758a5a81bf0e7452d8025002a015406f80eb8b5a046a06fc07101420e7448a8025002a015490490ff018e16a404d8e2d05220a547158e3104c6126c3368026818f01c41ce802531362e2401386670cda2e3c00c826308b211cc7404027873a2e2cac6802717250286012801500aa004c0a6855701fe1db42d680a1241243fc85d96ff0506031c05f82c50e421aba050c025306205940a680250b5a482487f801305064e1c44b98310fa6149c2d480c70aae463c1628025029a16a42d690ff018e155c8c792510fa660c49c381170a4e225c06f80eb1d822cd405040ffa386004c2d680ff02460464576412387460e745c58a5b170207ac9408967081e0bcc13c411981fe470c2d4978f0b5a155c0c787d33062149c94f823081ff16a4bc791c3002616b4b7f827701fe0e745c58a5b003207ac331828704f103fe2d6919881434b1411785a92386155c0c785ad01422afc204840f03aa482487f82091272031c088889b0fa6386c08b8aef095e0c82050d2c50b5216b42ab91c30812103c0ea90ff22aa082406381110142386c170813481e31acc1ac82eb2689037e0d5918d090a0d3a05ac03b16a5011e2af80470245028e4e5943f1345026ec0d812914ce04dc52d40918c624f5202ac00700024ddc5c48055000e19cc0008adf00aa001c3368673000226cc0488b8b306206041318b832fa2065a048c055000e000407f80288113172452d4055800e00e4000802921d24ddc5c48b970d8e01545c6867117062b7cac382dd117222ec5c888570f220d94b548b8703e22cda02ac039000243a45cb802926ee2e245c184590f5100e60038b93000300e489a87370ab2015404493770122015404480a317e219c401c838301be00043ef814d013630da000c0550112028c01c80df0f9643a49bb80008137140c7b6400197e20a342a593a321ca105c0b082b5055a472445a8f61133600047b68f751eb60c1c04d40a3811201540514091984227442c28c12811300e489a873726ee024404485590b2d02260488089016a08e4336867300720e0c06f91350e6e1f7c2ac9831030205341318f571c56121c0c64091811202d411c866d0ce600e41c180df226a1cdc04887df0ab260c40a682631eb502d601c91350e6e0244339899326ee037c01c8aed226a1cdc05a866d07061f7c2ac9831029a098c00c8f5a816b166c2c78559163d0226336867315ee19b41ce89ca80f7306c61d82dd186900e603d866d00722fac9bb87cb162619cc014983118360e0c22c82630032272c2c7902c80f700e402a8c370ce2028a01cc42d00aa00a406f91350e961f2c874937707f2180c0448c4d00f62d44361823b298e1ef4439886f100e0e2c1ba80a3298e21bc3fa823b1842180c1468bf10072010466b863d0d9e09cc3ed91bb234a1fec16096d105c603c41a1407ba6ee01540448c2121d2313401486030c3a10b406f91350e961cd43e580b500f62fc411780390c4621944378871100e335c3e486fb188a1af48ca8bc6816b015404480a395fa0e744e84089b0624ddc3e58b130ce6022430e83830e86098c00c8139050202fc576928f037101ee3e98351017a44d439b87cb08964a2498f87b90ab5015608c8055085a00a403d93770f960154589802901be028c05a89cb1836163c22c8f712f4a077a05ad37701be00a402a87cb162605f405186710c5a18c4a4391470fbe0e0c0a680b508b238dc7b88f590b1e0a7c4c9417d833e187408c817d0051067e08c8055085a02c4014417d8146587c0cf8c2682e7587c53540b18d8e0524a6b886510ce42f444680b08293028cb0f8c2682330464874867107060c2c4ea4119a6ee43a46128055085a00a461d86030c3e21b441d8bf5023230c42c387be823300a48748c3b0c060154216861f10ca21c489a874b26ee30945fa84590c7a09b43e486bd0f663124381874321c621b441d8173023213fc0a490aa82e700a49bb90e9184a1164035848d0293163c4ea4119a1d230ec08c822f04760adc1a88b548233440c3ef90e917ea)))) (q (q (ReplayFast.packedGroup 6 0xc2c58c4e802b01cc67591a30406049c02d82b5056209da002c3a10cca30e42dc8c1500e617342e5815f180a33ac0244001800a006c0058399000a000402180150072001400580010732010c00a81a5156e006401a861d00160e640028001008618d401880e7045e61441a8812e8063172400a4019806a180c30e800b07320014000804300620054099802715d22bd43b68af304522bbc3e980190f7900d60058399000a00040218015006a19c48c8403580160e640028001008600540138034800300c400a80050016009c007829b0ce205b41cc81a5008a000409986030b9a2ef43de823b168a17e405e403180160e640028031008600540d2802700360114000876b1c0a0a6c1cc8043286619cc338816d28de05740d2875723ba17348f387d30d8e01045a24045a312010ea1985ad0baa015489a8be123c62f4c39b86730ce215640b28bdd01022f5a018c00b002a00c401cc5c92c8900c60058015000a009c00d800f006200d62e48af480631db4000876b1c0a0edc3398671006a045403d80310b92035c0734031989a309461881b51891006e192867302c9005600580050036005401880270e86292c40d81e880631d0c3398165006200043b58e05006a206c539817314ed00d63398671001e1db401a8c37029230ea01ac165006a00e46188bfb183210cc4a4403982ca00d405c8039180e01445fc4039886608a40588c24806b30b46108229180500c633981650ce20e64b228a6117ae00c45e980450eda48aa018c229008a0ba200ac01b000a1d0c005839928660054339867102ca00c45308bdd17ae2f4c480858f179e10cc59996b92b7900c600280150ce6059433894330036002c000876b0b5a38140188a6d14e629dc534815514cd00c68818005001600042d6867302ca19c4a1987432346080c9ab94210ee20d2c15a83e12f1625b419f8f3909fa393cad2929f046200c41e588f5035210cc36386fc802b0014a19801b0e8618d40138015120a292c5798d810ee2468c9ab8b010e3a0f445768afd0cf20d1c3548afa803700143a186350016009c00d9433006a00544828a4b2346080c9ab8127063a543c9d1877115da1c7433c86d103c64e1c0ca8230806b19c401a80390baa30ea01cc39921e219cc0b29433000216b42ea8bcb184a305c1b98ebc806b19cc0b2867128660e643b98753006a180c0218bdd0072091c61085ad136e304a01acbd7177229b200dc00500160e6400d80350ce619c40b2804718622f546168c2701ce04ac4549850808f001401a867302ca006c0058399008e2f74b0f8be0808f19cc338804702ca01a43a185c72c3e2d445e38c03186e095c9268c4480d331345e58b5506d631242e39783180d011e33981650e864cc41e890c1008e171c60340478172171c08e8c02806b00143a1800b004e005457480350cda2bdc02398310269011e12b938b15f500d60138af50c6a171c0078aef25d619e200dc0050e86009c00d8ae915ea00d486081ce806b002c00a8005004e04d40e7978326a22bec12b8af680370014874857d001619cc3388165003629b45358a730b8a299c3b68ab714d21f4c29b81b514aa059c538883500d200d200dc0050ce605940058399003659144928bdd001e171c3b682e917a61f4c06681b517b5006e002875911f22842002c00b0742001400d9351180a17542e38c2e8037002c1d08025000a19bc6258073270e2d4c189804702be172400d404780160e8401280050cde312c18986c705ae02640238c4b2c3e30ba023c07323464d449ab832f180a0f44297401b800630ba002c02500e618d400583a11872180c33a801b2c22057c099806d00d6011c2e78005180901ae012807306be30e44a38221300201aa036c0732bbe0092035c05b0f7a2f22023c02500e646bc8a98bc92c220d7c61c935303fa255402380f100b61ef2023c6b123a9006e00583a1002f005c617400b804e2b7c00d8b8f00162e0a00dc66b0cca00ec0e2400b8016006c52d8047171601ac075805480d7006c52d802715be071401d85a50cde2e4c2e68b87045a1d3c35a844302f201b45c8404780360222005c01b14b6058c00d802715be01cc5c08f730cd62e3c0a1800b0b5a50cc5588b8905f23e0200dc02715be006c0398b810ce619ac3388f73066a2e3c5c680470126006c0398b81004e2b7c7b98673066a19ac5c78671171a011c3a185c7170a1f4c4808b3716fe3f5c2e28b9100ee2e1a00dc02715be0fe400d87670ce619ac3388055066a2e0c5c78b8d0ed601ac5cb812b0ea61b1ca2683d1156a4d5c204816f17160cbc43a850d111e1c32035c8170e8601ac8608ceb2cdd01ae48a8d8116fe3b9459b806b170a171c049c5d5171501aebc18b9106d6177c5c5401b804e2b7c0e2803b014a19bc3328b8317262e3c2d29141114e1e4400d818926a22e1403285091df20ac412580cb0d7a6004204911b05a9006eac793cd07a214349ab8b8a8017009c56f806b056a0acc00580930036071401d935100c9006e56f82b500d61d0c339866b0ce2472402a833517062e3c5c6857d0ed6205c2078603258622d4a8890eb170a007400d801f2f0624040a08381037e186c26a85c10e81024e56f807317021d0c339866b0ce23dcc19a8b8f171a180c02390e90afa4b0c5c281cd12022cdc5bf8fd71722018403bc9150199) (q (ReplayFast.packedGroup 6 0x7e01d801e804b00ec01240a380762c2a048c03b0121028601d80f4813b00ec19540998076067204bc03b1201024e01d85f2811b00ec40d408980760482043c03b044d020e01d92f6810300ec9f5407780162bd200ac01506e1019601d807724a601dc00c806480f700ec3b8407780ee055a03cc03b2bf6067203bc007063101ce01d87710406005a038c993065a125a036c00b065901ae003802c80d3002401440678b4200c2031c4330061016e284803080b300ec8604051890600c2027c4810061012e2438030809312240184047890a00c2022c47f0061010e0f183f4807f10d4018403b8e9200043a287430076274a01ac0350d961afc6b940399ac6018c6b24035855e35aa018c00b15da002400089c0805b002c00089928053002c4c94027944a0004004800b1645008e0058b07001200044ef401f818211b2008c02107de4f5c14b400b8016004400384b8802300442f880290ee6007c0008049008a26ca00fc28d005a001c3a48011051a50cc013801f00464dac87b803100a218c42d69667226a01fc3ad858f21c627344c0833d20ea025a018c011006a00c4aa29204806300d400f802321ee4dac029820f0052001c3b9828d028a4a040f0862f0062272c188814a806b007c01190f726d60ddc1ab8029000e0044a1980270ee60a341d1858f00fe1dac2d681e100724a04b82862f006900e687b936b00a60ddc1ab80070e9245e46b0862b2e0600d65eb84351c9d007e0089433000e0a3492b808714a64b54a4380852386471ca86979901a2007c1868035034e26041d18a608047001c014877307de004414680430b5a078401c8023007e51b41c7873d06a603240258079137a01c473f82911d1900fe01c8023017e001c146828106cd008e0038011286600e414680430b5a07843a4822f00a200fc02793a3008e008a027c22f0cce008a01fc029000e010cc1880ab04ba08bc01c828d002216b40f0877307de0144a36804b00f204fc52e812d007d012e21888f4808f4b94008936503420f0421a84310a3e2ff2011c00701560a341b3809d0672008a01cc011051a010c3b5874900521dcc0258643008e00e439f838f2eca086c02980d91c0d00e601480112866001c01380430ed60a343a4831b0ee616b402580470c861d041c681310c9e198cb24803903c214c42be8755250217dc165842d089613442a7946d10a2213c43590bd014609043bc4047a8661dac2d6804b0c9e198c01c800707de1d2463c839106f251f41ca8051008e013c0e085fd03a5011e22e8f392409010e00380290ee60fbc0089433004e0a3489a87370eb6010c2ac855b162601fc2c780c3137e27341728459011a011caa180588087004489a8739000e50cc013828d00860782028c0e128da0ca2023ceb3053240fa014c0290015010e2c0807f072100a60108007035d0046005804700220a340798043001e02bc01483a319c1009e4e383a317a5002e0248767004e002a023c04700930a340164011851a00b402380110086198c0248001074600845f0961f17b1012602380430022198c1468101139a0084b0f89d4808f1d9c0138007001500461468047000e000400880271365011e14680472cf63b8c0418368808f011c14680430a1a012400083a300e22f5c2e283270b92298406287ed2d9d0126286828d137e04044e583390b8a1c344e2888d10ce17240628980808f1c0c146857d1ded010e4e483a317a9009e0218049004e0e742ea89c90b8e4d444e140298b922602013c39d13960a348f18049027a43a41468743073a009c33389cd005216b43b6817f138e08a495b89c28053199c0234027851a19e4024828d00520f9c874839d0706233c02889c50b5a05fc2e485c71302270c0139147015207fc00b40518b8a17544e44049809201142f8839d1382003c1ce866d1396011433389cd0eda271c11495f513850126022839d02ca27544e880490cc6272c11c8199139e171cbc189c280930594022839d13a22754b0f89cc808b0a348f1839d13aa27241ce80550b5a271402287d3196501161ce8055138216b414689a3046a0114023c9c50b96270cafa93510cf101164d189c50cce198c4e889cb0666172c4f189c30d825e0c4e74043873a274a020c5ad00a900e60b580e30f1500d61c991f1261100c617780748053008400081010eb2008400088cf0a25009e03385e701d1009627680c11d51006e00089d280331d148f5401789a206f40e0811f044900560048000801700044d94005800e0002001c377064500060138001000600140058af50cd630a2005c00300160e6400080150e8617242e380170ce219ac6198a6f17fe2404bc187d3178a30f412b8b4c802f171c2e4800300160e640008015000a1d0c0138af914962bbc331978310361f4c57b8afb15d2095c09a40058002000c0058399002a009c00b8af90cce198c2ea800515ed005e33986710cd630cc2ea8004802b478c3358bd8800b1d0c01485ad000a17342e580150cd6292c57791a326ae1f4c4809160802b29bc5ff91a326ae2404588400595e219ac60740038002002c1d080731882001400a87df02be000c2e685cf04d2305200ac00b074200940008c410cca005a002c00b074200940008c410cca005c0058025074200046208665000a169c00a815f0592000e03980250cd2199411f8947016a) (ReplayFast.packedGroup 6 0x5a1a03bc00b00ee08040094077809a005406a924880eb028c29b86ab05ce129c049401380264dd2002c05d309600cc00e85d5013e01d403b8193000a01c405b801f015217fc10090ea8153007404f85d5000a01c402e984b006601d40c98077016e007c05c8073015208aa05cc0d521d5001604f873901725b742ea80048173175404f873901c60b34025967e8153023427780b903f6077405440b98e7201a4046852100664bbc277802b01d202e4166819b079902e603b806900ba1754c25801d00e202dc875801e811b00cc03492ef00ba13bcc2598a10a5a034c086808d00de007c04f80b500ee02da021c52d0f762962002c005008502de00280b8816300140c340a7800a02da051c0050315017e002805e8117001404540a1800a037204cc00514bd0246002845c811f00144de4089800a4f5a043c0052901020e0029644802b43a400a407fa6ee005203ec5ab002901de3ae801480eb1d6c00a40738ce6005201dc005007501c600283ee80df00141f6406d800a081a035c005041501a6335801480cf198c00a4063800a26fa030c00506cd0176338801480ab16b400a4039800a0fbc02f93d703c617e413d804b00720df40818cb48097001438983ee806f14dc8994011802a002c0168673002a002c008802d018219ac4e6803721d258744ea4037800a0054005802d0cd600444d989cd0182012c4e58053009a271c06585ad0ed659149d185c91302171c4e185370fa64d3c04c80372055014e4e2803f02b601844ea404b802a002c338802c808f0aec9058c1e806b00d401f82a2808308943c380150ed618a4044403d809a2c4c7ef4029aa8e0052011c0050046304c6078c0d0196180c0f694f4804b50cc00a4021802a50cc604401b835a39e40678e0c800b001400cc00b0059001e3338014800b006c0038001002a0104934806b002a01543b58005102e507c5cc4005802a0014020804d0a6e4dc4043840b014e13d4a0192b4800b00549408015000e02c400a862d00de01543b585572c76154400386d1102e544400289b3004200641a88025096600a401bc9a30476272a014c9d513962744a2689cc804b070400b85048043005402a85570c5a01bc3b58551000e01e412982f7157e1c2c99880a3037e0f0c0504019806e4c7a008c0010017006405780090016264c003800b00220064010800900ee2bcc58085c523a60c9c45b85c910ce292c0628a1b05a202ea00cc011000e006200fc01f004a3acc0259084804b03340678eb8803f41fc758804f20f10066010801900060fba00cc01f0032005400f9433001201a40128391061e014a012c01500d200a400f824d28660024bc780250b5a084424b805d28da0c5c02b800b008d00a600a801f2866002410c8169007a00a4029c13b27b6023a01ec00b002a007c004912f043a014c8ab8a83286608640b4802113260094108803c808f0ffc75881751f3d0096004807f0aaa463c03e401f800e43dc010800900da00540048007042243dc01083ef2866007c012978f001600f62fc8070804b00241c9837b02d2002c09d8992803f1b3400a40118006001c010800900d9000e001936b06ee0d5a001d36b000e000c03f8377071e014c0058021001208440ac812500ce00f4063801f00ee599c0e880dd0c6202549eb807500e5000e00a936b06ee0e3c005800700421dac04880db0422056400f8e4f002a001c004800b15d60ddc1c7936b0ed602441088159003e000c0c1817108020ff47258011092d007e00a8007004200f4b3395450415000e00a876b00160ddc1c7822f000e008402382f1000600c4737808309f2007a001c015000e000c7348377004200241c18e71004a39bc0318af90c6e032c73a80fd0e2a0d5427885ab0a59018e00a80090cc6199c57b80c3007e5e040318af115f604545774047808e033c0ba8f7d004a3dfa048c557012102be026800e813f44d400a4095a70e00542d68095226a00542d687370e16087a04ac015001244d4132875b0539021e29b804d036607fc2e1817701c644ea00dc01b001d01ce05d933b02a501be335806a809b1db400a4037810e0ada00dc009003600dc00480010082481201bc0d90ce2002400086730082175414683f90be20534ad28999034a080c05780ed23464d5c40b807b05620aac039806f0d76474408f804d0d02053c01b809f012a092204fc09f1c323a747368e8d1e0e03bc3d3409f83ee3f6c7e9809f1e1d036610181bb26ae076c8d1834b0baa07ca018c4770061035e23e8030819f11ec01840cd88f200c2065c459006103262c9803080ff002403f40b7844602da063c0212e050046004801080070084001406f815e01ba061c00915f9030600089d0812b187404a40bf8a1a00c205ec1b129ad02e60188285030e0aa4a838a5c816b1d6400a40b3802a0084058c6730059027638e807a80cb021c0c8403986fe033a00dc065003500560328014806b00d401c407380aa00c40208203284201cc9ab91a303c603b404e831d079502be675806a815716040184015802a274a01ec00706ee4dac01e9702813b17b405593a50cd61dac2d585d5001600b4003809d06ee0fbc03840ab8b5616b42ea82310016264c33886730cd627544e389cd139627140aa89d08153042c03d40a582c200c202bc44b00ae48bc35c82a68077278400580fb0001))) (q (ReplayFast.packedGroup 5 0x17dc003400d8006015401285d50afa002c00a40078006015401285d50016004401c8001001a004c00389cb007e41e40228eb0802b00040068007139614c401f81c71399004e00080c1011e272c02d8097138500260018055001647242fc80e48007006400a800300d20024005800113aa58744e64009801601cc0604003801601cc27f80030bfe0012001c01d00160054039806900ba000c012800d000e000406089cb007e27544e680bd00c5000e001806900e60054026803d0026017c00e80290e6e156c3dc801b0162439c004401d810e000a00dc0030036005402f80290e72035405083c88037156c39b8029010d004e00a80690016017403980010182272c4ea87a9139900360068c1b007e0082006c03b004e308460d94d703623092003c023182d000e03f8007001e001c00d806908e6017400a800b013e626c39c8ed70006080402596dd00261374a888009001a023a001c06908e6001c00d801500060244145805d001601b449c810f02120adc05280572f71001e00d806900ba01cc005801d00d602440458007021e04249ba8095051609ac15b401d80ba007401482010e6e4dd42ac80a10b86020463e401d802a492200dc07323de027c39b80f900d201cc27f805d0016006c00080c100a6273200dc00b0002272a001c0930005002600d80090092035c759401b9d6e420c027908e80133ae402290848007000c00e80a522ea438402e82ad0036085c038800900fe02da00dc0a500220ab403982b50dee006c00f8c952142425c8248637187d007e37b80d720d6426438282a3015603246778025008d006e37b803100a200d48534003800e000c039801d0109004e05b800980124214847803120fd00260049083019a41f2004c05101ae41e2003c003021a004403b85ff0422001600080c1136602fc0414003800a000c00380730059001e00380150111001e019801d005600144af8007043a0f1a003c005000e004c33c8009002a029c15b4013800a0174001802c8013001406a8033000e11bc0898105014a0024c25805d26ca18c4316960300c1002604e80d50066001c2378113014a0024368807a8013044c03b85ff01aa0014068802b05620aac2228217015a00140018012800b00cc00c805d00e6001401b8077239e006402e8073000a03440698007005e00ac00e8009016a016403a400981a2006402e8073000a0134b58400581aa00cc003846f309602940048005011a149a004c0d50066001c23780a5020e0344069806f003e002403b802f003a068c0a8801b002a0262003c06700d2001c78140778066035403b807f08d901de0888109014a01dc049d84b26a2) (q (ReplayFast.packedGroup 3 0x6003800f003201cc0058007009a00043b980050fde0042000c0010166001c005800d000e0004059852700260022000c00b00022752009c007003202cc05a80130a6e13bc032804300b201e2009c0690031003600280108013003c003c00b000e01a40164007800e000c02a800b0136002c016805d00e60032003c00300aa00942ea800b003201a400480071626017403980413096112c02c9787002a17f400892950036004c00b401b80be25043704017801604ec4d98017008a39f41c48e32802f3d941c4901c802b00640018055000e0174225800b002e01ea003c01900d2000c9d2801900e6017403480030012) (ReplayFast.packedGroup 0 0x1800100fa02ba000d7a500024cfc000800726ca1ad400585270019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39595 : (runProg 6 (evenMask 217) (s39595,get4 s39595 0) p39595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h116 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7489,(R u1 Z4 1)⟩,⟨Z799,(R (R Z4848 u76 76) u100 100),Z799,Z799⟩,⟨(R u28 Z1623 28),(R (R Z5460 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2507,Z6650,Z2507,Z2507⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3818,Z7775,(R (R Z189 u76 76) u100 100)⟩,⟨Z950,Z4984,Z950,Z950⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨Z2719,Z6799,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4126,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R (R Z5101 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,Z5750,Z2035,Z2035⟩,⟨Z2877,Z6925,Z2877,Z2877⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4736 u27 27) u76 76) u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1282 u91 91),(R (R Z5314 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2244,Z5869,Z2244,Z2244⟩,⟨(R u111 Z3256 111),Z7198,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,Z7535,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4869 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R (R Z5478 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6727,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3859,Z7814,Z269⟩,⟨(R u28 Z987 28),Z5007,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1900,(R Z5661 u100 100),Z1900,Z1900⟩,⟨(R Z2769 u125 125),Z6825,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4318 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5151,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z5777,Z2071,Z2071⟩,⟨(R u116 Z2923 116),Z6987,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4766 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1410 28),(R Z5361 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2260,Z6074,Z2260,Z2260⟩,⟨Z3372,Z7258,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7601,(R u1 Z41 1)⟩,⟨Z885,(R Z4899 u76 76),Z885,Z885⟩,⟨Z1746,(R (R Z5501 u27 27) u91 91),Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z6748,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3927 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,Z5038,Z1049,Z1049⟩,⟨Z1953,(R Z5690 u100 100),Z1953,Z1953⟩,⟨Z2827,Z6858,Z2827,Z2827⟩⟩,⟨⟨Z483,(R (R Z4354 u27 27) u91 91),Z483,Z483⟩,⟨Z1206,(R (R Z5209 u27 27) u91 91),Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7048,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z4801 u27 27) u76 76) u91 91) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1484,(R (R Z5424 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u109 Z2339 109),Z6306,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3437,Z7299,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7672,(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,(R (R Z4953 u27 27) u91 91),Z911,Z911⟩,⟨Z1790,Z5549,Z1790,Z1790⟩,⟨(R u116 Z2693 116),Z6771,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4028 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5078,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2856,Z6892,Z2856,Z2856⟩⟩,⟨⟨(R Z518 u27 27),Z4546,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1227,Z5263,Z1227,Z1227⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨(R u121 Z3056 121),Z7124,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4829 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1582,(R (R Z5442 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6418,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7497,(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R Z4853 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5464 u27 27) u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6714,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3825,Z7782,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z968 u91 91),Z4988,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1836,Z5634,Z1836,Z1836⟩,⟨(R (R Z2743 u54 54) u61 61),Z6806,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4150,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5118,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z5756,Z2042,Z2042⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6933,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4746 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1302 28),(R (R Z5318 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3319,Z7216,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7542,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4874 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5489 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z6733,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z288,Z3863,Z7845,Z288⟩,⟨Z1002,Z5011,Z1002,Z1002⟩,⟨(R u109 Z1908 109),(R Z5666 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2803 126),Z6833,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4322 u27 27) u91 91) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5175,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),Z5781,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2946 57),Z7005,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z654,(R Z4774 u76 76),Z654,Z654⟩,⟨(R u28 Z1414 28),Z5375,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2271,Z6114,Z2271,Z2271⟩,⟨Z3382,Z7264,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,Z7608,(R u65 Z64 65)⟩,⟨Z892,Z4905,Z892,Z892⟩,⟨Z1758,(R (R Z5505 u27 27) u91 91),Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z6752,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3982 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z5042,Z1056,Z1056⟩,⟨Z1960,(R Z5698 u100 100),Z1960,Z1960⟩,⟨Z2833,Z6868,Z2833,Z2833⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4366 u27 27) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1212,(R (R Z5215 u27 27) u91 91),Z1212,Z1212⟩,⟨(R u46 Z2147 46),Z5840,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7060,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4806 u27 27) u76 76) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5429 u27 27) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6330,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3447,Z7366,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,Z7704,(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R (R Z4957 u27 27) u91 91),Z915,Z915⟩,⟨Z1805,Z5571,Z1805,Z1805⟩,⟨(R u116 Z2699 116),Z6780,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4038 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5088 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z6896,Z2862,Z2862⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4598,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1231,Z5271,Z1231,Z1231⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7145,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z770,(R Z4835 u76 76),Z770,Z770⟩,⟨Z1594,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1594,Z1594⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6466,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z7513,(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R Z4858 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1659,(R (R Z5469 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6718,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,Z7790,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),(R Z4992 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨Z2749,Z6812,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z369 71),Z4246,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5132 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨Z2907,Z6939,Z2907,Z2907⟩⟩,⟨⟨(R Z625 u45 45),(R Z4750 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5323 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2252,Z5994,Z2252,Z2252⟩,⟨Z3335,Z7227,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7567,(R u65 Z32 65)⟩,⟨Z871,(R Z4885 u76 76),Z871,Z871⟩,⟨Z1723,(R (R Z5493 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u116 Z2602 116),Z6737,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u116 Z1009 116),Z5017,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6848,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,(R (R Z4332 u27 27) u91 91),Z440,Z440⟩,⟨Z1193,Z5184,Z1193,Z1193⟩,⟨(R u57 Z2086 57),Z5785,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7017,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4782 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R Z1418 u27 27) 28),Z5404,(R u28 (R Z1418 u27 27) 28),(R u28 (R Z1418 u27 27) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6138,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3388,Z7268,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7636,(R u65 Z68 65)⟩,⟨Z901,Z4915,Z901,Z901⟩,⟨(R Z1762 u100 100),Z5511,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,Z6757,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4002 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,Z5052,Z1070,Z1070⟩,⟨Z1969,(R Z5703 u100 100),Z1969,Z1969⟩,⟨Z2848,Z6880,Z2848,Z2848⟩⟩,⟨⟨Z491,(R Z4486 u100 100),Z491,Z491⟩,⟨Z1219,(R (R Z5219 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2164,Z5844,Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z7074,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4810 u27 27) u76 76) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z5433 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6374,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3489,Z7402,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3784,Z7713,Z161⟩,⟨Z924,(R (R Z4962 u27 27) u91 91),Z924,Z924⟩,⟨(R Z1815 u100 100),Z5586,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2707 116),Z6788,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4046 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R Z5092 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5736,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z6905,Z2866,Z2866⟩⟩,⟨⟨(R u28 Z552 28),Z4678,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨Z2223,Z5860,Z2223,Z2223⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7154,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z779,(R (R Z4839 u76 76) u100 100),Z779,Z779⟩,⟨(R Z1602 u91 91),(R (R (R Z5451 u27 27) u91 91) u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3528,Z7460,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,Z7518,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4864 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R Z5474 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6723,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7802,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),(R Z5000 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1896 u45 45),(R Z5657 u100 100),(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨Z2758,Z6818,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5772,Z2058,Z2058⟩,⟨Z2914,Z6974,Z2914,Z2914⟩⟩,⟨⟨(R u109 Z632 109),(R Z4757 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1406 28),(R Z5340 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z3353,Z7241,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z7584,(R u1 Z36 1)⟩,⟨Z879,(R Z4889 u76 76),Z879,Z879⟩,⟨Z1729,(R (R Z5497 u27 27) u91 91),Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z6742,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,Z3883,Z297,Z297⟩,⟨Z1023,Z5025,Z1023,Z1023⟩,⟨Z1931,(R Z5678 u100 100),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6852,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,(R (R Z4346 u27 27) u91 91),Z459,Z459⟩,⟨Z1200,Z5198,Z1200,Z1200⟩,⟨(R u121 Z2117 121),Z5796,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z7038,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,(R Z4792 u76 76),Z689,Z689⟩,⟨Z1461,(R (R (R Z5419 u27 27) u91 91) u100 100),Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u100 100),Z6166,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3425,Z7283,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7659,Z88⟩,⟨Z905,Z4931,Z905,Z905⟩,⟨Z1773,Z5541,Z1773,Z1773⟩,⟨Z2657,Z6763,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5062,Z1076,Z1076⟩,⟨(R Z1975 u110 110),(R Z5707 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2852,Z6887,Z2852,Z2852⟩⟩,⟨⟨Z506,(R Z4500 u100 100),Z506,Z506⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨(R Z2183 u110 110),Z5848,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3045 121),Z7088,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4816 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1574 u27 27),(R (R Z5438 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u111 Z2432 111),Z6398,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3498,Z7425,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z165,Z3801,Z7769,Z165⟩,⟨(R Z942 u27 27),(R Z4979 u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1820,(R Z5596 u100 100),Z1820,Z1820⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6794,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4064 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R (R Z5097 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5741,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2873,Z6912,Z2873,Z2873⟩⟩,⟨⟨(R u28 Z556 28),Z4718,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1270 121),Z5297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2233 111),Z5864,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7193,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z787,(R (R Z4844 u76 76) u100 100),Z787,Z787⟩,⟨Z1606,(R (R Z5455 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u111 Z2487 111),Z6578,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7490,(R u1 Z5 1)⟩,⟨Z800,(R Z4849 u76 76),Z800,Z800⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5461 u27 27) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z190 u100 100),Z3821,Z7777,(R Z190 u100 100)⟩,⟨(R Z964 u91 91),Z4985,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1829,Z5618,Z1829,Z1829⟩,⟨Z2735,Z6801,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4130 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5102,Z1129,Z1129⟩,⟨Z2036,Z5752,Z2036,Z2036⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4739 u76 76) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,(R (R (R Z5315 u27 27) u91 91) u100 100),Z1288,Z1288⟩,⟨Z2245,Z5871,Z2245,Z2245⟩,⟨(R u111 Z3257 111),Z7203,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7538,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4870 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R Z5479 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6730,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z270,Z3860,Z7822,Z270⟩,⟨Z997,Z5008,Z997,Z997⟩,⟨(R u109 Z1902 109),(R Z5662 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2770 u125 125),Z6828,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4319 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5160,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,Z5778,Z2072,Z2072⟩,⟨(R Z2928 u128 128),Z6988,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z646,(R (R (R Z4769 u27 27) u76 76) u91 91),Z646,Z646⟩,⟨(R u28 Z1411 28),Z5363,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,Z7604,(R u1 Z42 1)⟩,⟨Z886,(R Z4901 u76 76),Z886,Z886⟩,⟨Z1755,(R (R Z5502 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z6749,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3974 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,Z5039,Z1051,Z1051⟩,⟨Z1954,(R Z5691 u100 100),Z1954,Z1954⟩,⟨Z2828,Z6859,Z2828,Z2828⟩⟩,⟨⟨Z484,(R (R Z4358 u27 27) u91 91),Z484,Z484⟩,⟨Z1207,(R (R (R Z5210 u27 27) u91 91) u100 100),Z1207,Z1207⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5810,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7049,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,(R (R (R Z4802 u27 27) u76 76) u91 91),Z705,Z705⟩,⟨Z1485,(R (R Z5425 u27 27) u91 91),Z1485,Z1485⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6318,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3443,Z7300,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7697,(R u71 (R u65 Z115 65) 71)⟩,⟨Z912,(R (R (R Z4954 u27 27) u91 91) u100 100),Z912,Z912⟩,⟨Z1791,Z5566,Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z6774,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4030 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5082,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,Z6893,Z2858,Z2858⟩⟩,⟨⟨(R Z519 u27 27),Z4562,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1228,Z5266,Z1228,Z1228⟩,⟨Z2198,Z5853,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7137,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4831 u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1583,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1583,Z1583⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6422,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3506,Z7440,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,Z7500,(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R Z4855 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5466 u27 27) u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2538 121),Z6715,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,Z7783,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),Z4989,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1839 u52 52),Z5636,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4172,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5126,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨(R (R Z2902 u54 54) u64 64),Z6934,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z568,(R Z4747 u76 76),Z568,Z568⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5320 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨Z3322,Z7222,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7547,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4875 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R (R Z5490 u27 27) u91 91),Z1706,Z1706⟩,⟨(R u116 Z2590 116),Z6734,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u116 Z1003 116),Z5014,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1909,(R Z5667 u100 100),Z1909,Z1909⟩,⟨(R u126 Z2806 126),Z6834,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4323 u27 27) u91 91) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5176,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u100 100),Z5782,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7008,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z657,(R Z4778 u76 76),Z657,Z657⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5378,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2274,Z6118,Z2274,Z2274⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7613,(R u65 Z65 65)⟩,⟨Z894,(R (R Z4906 u27 27) u91 91),Z894,Z894⟩,⟨(R Z1759 u100 100),(R (R Z5506 u27 27) u91 91),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2647 116),Z6753,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3986 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z5043,Z1058,Z1058⟩,⟨Z1962,(R Z5699 u100 100),Z1962,Z1962⟩,⟨Z2836,Z6869,Z2836,Z2836⟩⟩,⟨⟨(R Z488 u76 76),(R Z4472 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1213,(R (R Z5216 u27 27) u91 91),Z1213,Z1213⟩,⟨(R u46 Z2149 46),Z5841,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4807 u27 27) u76 76) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5430 u27 27) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6346,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3469,Z7369,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z7705,Z141⟩,⟨Z916,(R (R Z4959 u27 27) u91 91),Z916,Z916⟩,⟨Z1808,Z5575,Z1808,Z1808⟩,⟨(R u116 Z2701 116),Z6784,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z334,(R Z4040 u76 76),Z334,Z334⟩,⟨Z1105,(R (R Z5089 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z6897,Z2863,Z2863⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4618,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1232,Z5274,Z1232,Z1232⟩,⟨(R u111 Z2220 111),Z5857,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u116 Z3105 116),Z7147,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z771,(R Z4836 u76 76),Z771,Z771⟩,⟨Z1595,(R (R (R Z5448 u27 27) u91 91) u100 100),Z1595,Z1595⟩,⟨(R u111 Z2444 111),Z6470,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3524,Z7455,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7514,(R u1 Z17 1)⟩,⟨Z811,(R Z4859 u76 76),Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5470 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,Z7793,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z4995 u100 100),Z973,Z973⟩,⟨(R Z1893 u45 45),Z5643,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2751,Z6813,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4254 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z5769,Z2053,Z2053⟩,⟨Z2908,Z6941,Z2908,Z2908⟩⟩,⟨⟨Z626,(R (R (R Z4753 u27 27) u76 76) u91 91),Z626,Z626⟩,⟨(R Z1339 u94 94),(R (R Z5324 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2253,Z5998,Z2253,Z2253⟩,⟨Z3337,Z7229,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7580,(R u65 Z33 65)⟩,⟨Z873,(R Z4886 u76 76),Z873,Z873⟩,⟨Z1724,(R (R Z5494 u27 27) u91 91),Z1724,Z1724⟩,⟨Z2611,Z6739,Z2611,Z2611⟩⟩,⟨⟨Z294,Z3880,Z294,Z294⟩,⟨(R u116 Z1012 116),Z5018,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1925,(R Z5671 u100 100),Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6849,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z452,(R (R Z4334 u27 27) u91 91),Z452,Z452⟩,⟨Z1195,Z5187,Z1195,Z1195⟩,⟨(R u57 Z2099 57),Z5786,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z7018,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z679,(R (R (R Z4784 u27 27) u76 76) u91 91),Z679,Z679⟩,⟨(R u28 (R Z1419 u27 27) 28),Z5406,(R u28 (R Z1419 u27 27) 28),(R u28 (R Z1419 u27 27) 28)⟩,⟨(R Z2291 u76 76),Z6142,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3390,Z7273,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z7639,(R u65 Z69 65)⟩,⟨Z902,Z4921,Z902,Z902⟩,⟨Z1763,(R Z5531 u100 100),Z1763,Z1763⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4004 u76 76) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,Z5053,Z1072,Z1072⟩,⟨(R Z1971 u110 110),(R Z5704 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2849,Z6884,Z2849,Z2849⟩⟩,⟨⟨(R Z492 u76 76),(R Z4488 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1220,(R (R Z5220 u27 27) u91 91),Z1220,Z1220⟩,⟨Z2166,Z5845,Z2166,Z2166⟩,⟨(R u57 Z3029 57),Z7075,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1556,(R (R Z5434 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6378,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3491,Z7403,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z162,Z3786,Z7714,Z162⟩,⟨(R Z938 u27 27),(R (R Z4963 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1816 u100 100),(R Z5588 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2710 116),Z6789,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4048 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,(R (R Z5093 u27 27) u91 91),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z5737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z6906,Z2868,Z2868⟩⟩,⟨⟨Z553,Z4682,Z553,Z553⟩,⟨(R u57 Z1242 57),Z5294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5861,Z2224,Z2224⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨Z780,(R (R Z4840 u76 76) u100 100),Z780,Z780⟩,⟨Z1603,(R (R (R Z5452 u27 27) u91 91) u100 100),Z1603,Z1603⟩,⟨Z2472,Z6530,Z2472,Z2472⟩,⟨Z3530,Z7461,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7531,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4865 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5475 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z6724,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3841,Z7804,Z247⟩,⟨(R u28 Z981 28),Z5002,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1897 u45 45),(R Z5658 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2761,Z6820,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5143,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z5773,Z2059,Z2059⟩,⟨(R u116 Z2916 116),Z6976,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4758 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1407 28),Z5348,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2257,Z6026,Z2257,Z2257⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,Z7587,(R u1 Z37 1)⟩,⟨Z882,(R Z4892 u76 76),Z882,Z882⟩,⟨Z1735,(R (R Z5498 u27 27) u91 91),Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z6743,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z298,Z3884,Z298,Z298⟩,⟨Z1032,Z5027,Z1032,Z1032⟩,⟨(R u46 Z1935 46),(R Z5679 u100 100),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2821,Z6855,Z2821,Z2821⟩⟩,⟨⟨Z472,(R (R Z4349 u27 27) u91 91),Z472,Z472⟩,⟨Z1203,Z5201,Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z5800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z7040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4793 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5420 u27 27) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6294,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3427,Z7286,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z7660,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R (R Z4937 u27 27) u91 91),Z907,Z907⟩,⟨Z1779,Z5544,Z1779,Z1779⟩,⟨Z2658,Z6764,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5066,Z1077,Z1077⟩,⟨(R Z1976 u110 110),Z5710,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2853,Z6888,Z2853,Z2853⟩⟩,⟨⟨(R Z514 u27 27),(R Z4502 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1224,Z5240,Z1224,Z1224⟩,⟨(R Z2185 u110 110),Z5849,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3046 121),Z7091,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4824 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u27 27),(R (R Z5439 u27 27) u91 91),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u111 Z2433 111),Z6402,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3500,Z7426,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z166,Z3803,Z7770,Z166⟩,⟨(R Z943 u27 27),Z4980,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6795,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4074 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R (R Z5098 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z5742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2874,Z6913,Z2874,Z2874⟩⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨(R u121 Z1271 121),Z5301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7194,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z788,(R (R Z4845 u76 76) u100 100),Z788,Z788⟩,⟨(R u28 Z1611 28),(R (R Z5457 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u111 Z2489 111),Z6606,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3547,Z7470,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,Z7495,(R u1 Z6 1)⟩,⟨Z804,(R Z4850 u76 76),Z804,Z804⟩,⟨Z1640,(R (R Z5462 u27 27) u91 91),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6674,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3823,Z7778,(R (R Z191 u76 76) u100 100)⟩,⟨Z966,Z4986,Z966,Z966⟩,⟨Z1831,Z5632,Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z6802,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4132 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5115 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z5754,Z2038,Z2038⟩,⟨Z2888,Z6927,Z2888,Z2888⟩⟩,⟨⟨Z564,(R Z4742 u76 76),Z564,Z564⟩,⟨(R u28 Z1290 28),(R (R Z5316 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2246,Z5872,Z2246,Z2246⟩,⟨(R (R Z3259 u125 125) u128 128),Z7204,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7539,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4871 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R Z5480 u27 27) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6731,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z286,Z3861,Z7823,Z286⟩,⟨Z999,Z5009,Z999,Z999⟩,⟨Z1903,(R Z5663 u100 100),Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z6831,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4320 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5172,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z5779,Z2076,Z2076⟩,⟨(R u57 Z2939 57),Z7001,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,(R Z4771 u76 76),Z652,Z652⟩,⟨(R u28 Z1412 28),Z5370,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2262,Z6098,Z2262,Z2262⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7605,(R u65 Z62 65)⟩,⟨Z888,(R Z4903 u76 76),Z888,Z888⟩,⟨Z1756,(R (R Z5503 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z6750,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3976 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z5040,Z1053,Z1053⟩,⟨Z1956,(R Z5692 u100 100),Z1956,Z1956⟩,⟨Z2829,Z6864,Z2829,Z2829⟩⟩,⟨⟨Z485,(R (R Z4362 u27 27) u91 91),Z485,Z485⟩,⟨Z1209,(R (R Z5212 u27 27) u91 91),Z1209,Z1209⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5838,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7052,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4803 u27 27) u76 76) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R (R Z5426 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6322,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3445,Z7302,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7698,(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,(R (R Z4955 u27 27) u91 91),Z913,Z913⟩,⟨Z1802,Z5569,Z1802,Z1802⟩,⟨(R u116 Z2696 116),Z6775,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4032 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5086,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,Z6894,Z2859,Z2859⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4582,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1229,Z5267,Z1229,Z1229⟩,⟨(R Z2210 u47 47),Z5854,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3069 u91 91),Z7138,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z758,(R Z4832 u76 76),Z758,Z758⟩,⟨Z1588,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1588,Z1588⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6426,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3517,Z7443,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7507,(R u1 Z14 1)⟩,⟨Z808,(R Z4856 u76 76),Z808,Z808⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5467 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6716,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,Z7786,(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z4990,Z970,Z970⟩,⟨(R Z1842 u52 52),Z5637,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2746,Z6810,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z367 71),Z4176,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5127 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6937,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z599,(R Z4748 u76 76),Z599,Z599⟩,⟨Z1322,(R (R Z5321 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2250,Z5982,Z2250,Z2250⟩,⟨Z3326,Z7223,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7548,(R u65 Z30 65)⟩,⟨Z859,(R Z4883 u76 76),Z859,Z859⟩,⟨Z1712,(R (R Z5491 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u116 Z2598 116),Z6735,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨(R u116 Z1006 116),Z5015,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u109 Z1914 109),(R Z5668 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2807 126),Z6835,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4326 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z5181,Z1177,Z1177⟩,⟨(R Z2081 u100 100),Z5783,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2949 121),Z7011,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z663,(R Z4779 u76 76),Z663,Z663⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5379,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2280,Z6126,Z2280,Z2280⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7614,(R u65 Z66 65)⟩,⟨Z895,Z4910,Z895,Z895⟩,⟨(R Z1760 u100 100),(R (R Z5507 u27 27) u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2648 116),Z6755,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z3990 u27 27) u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1060,Z5047,Z1060,Z1060⟩,⟨Z1963,(R Z5701 u100 100),Z1963,Z1963⟩,⟨Z2839,Z6870,Z2839,Z2839⟩⟩,⟨⟨(R Z489 u76 76),(R Z4474 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1215,(R (R Z5217 u27 27) u91 91),Z1215,Z1215⟩,⟨(R u46 Z2154 46),Z5842,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3019 57),Z7063,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5431 u27 27) u91 91) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6350,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z155,Z3782,Z7707,Z155⟩,⟨Z917,(R (R Z4960 u27 27) u91 91),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5579,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2703 116),Z6785,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4042 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R (R (R Z5090 u27 27) u91 91) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z6900,Z2864,Z2864⟩⟩,⟨⟨(R u28 Z549 28),Z4666,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1233,Z5275,Z1233,Z1233⟩,⟨(R u111 Z2221 111),Z5858,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7148,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z774,(R Z4837 u76 76),Z774,Z774⟩,⟨(R Z1600 u91 91),(R (R (R Z5449 u27 27) u91 91) u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u111 Z2446 111),Z6502,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3525,Z7456,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7515,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4861 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5471 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,Z7798,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),(R Z4997 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,(R Z5653 u100 100),Z1894,Z1894⟩,⟨Z2752,Z6814,Z2752,Z2752⟩⟩,⟨⟨Z386,(R (R Z4256 u27 27) u91 91),Z386,Z386⟩,⟨(R u7 Z1148 7),Z5139,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨(R u116 Z2910 116),Z6954,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z628,(R Z4754 u76 76),Z628,Z628⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5325 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨Z3351,Z7234,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z7582,(R u65 Z34 65)⟩,⟨Z875,(R Z4887 u76 76),Z875,Z875⟩,⟨Z1726,(R (R Z5495 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2613,Z6740,Z2613,Z2613⟩⟩,⟨⟨Z295,Z3881,Z295,Z295⟩,⟨(R u116 Z1015 116),Z5019,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u46 Z1926 46),(R Z5673 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2815 126),Z6850,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z453,(R (R Z4342 u27 27) u91 91),Z453,Z453⟩,⟨Z1197,Z5191,Z1197,Z1197⟩,⟨(R u121 Z2112 121),Z5787,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z7027,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z680,(R (R Z4787 u76 76) u100 100),Z680,Z680⟩,⟨(R u28 Z1420 28),Z5409,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6146,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7652,(R u65 Z70 65)⟩,⟨Z903,(R (R Z4922 u27 27) u91 91),Z903,Z903⟩,⟨(R Z1764 u100 100),Z5532,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2655,Z6759,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z5058 u27 27) u91 91),Z1074,Z1074⟩,⟨(R Z1972 u110 110),(R Z5705 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2850,Z6885,Z2850,Z2850⟩⟩,⟨⟨Z497,(R Z4490 u100 100),Z497,Z497⟩,⟨Z1221,(R (R Z5221 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨(R u57 Z3030 57),Z7077,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1557,(R (R Z5436 u27 27) u91 91),Z1557,Z1557⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6382,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3493,Z7419,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,Z3787,Z7717,Z163⟩,⟨Z940,(R (R Z4964 u27 27) u91 91),Z940,Z940⟩,⟨Z1817,(R Z5589 u100 100),Z1817,Z1817⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6792,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R (R Z5095 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5738,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2869,Z6909,Z2869,Z2869⟩⟩,⟨⟨(R u28 Z554 28),Z4694,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1244 57),Z5295,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2226 111),Z5862,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7163,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z783,(R (R Z4842 u76 76) u100 100),Z783,Z783⟩,⟨(R Z1604 u91 91),(R (R (R Z5453 u27 27) u91 91) u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6570,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3534,Z7463,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7532,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4866 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5476 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3854,Z7808,Z267⟩,⟨Z982,Z5005,Z982,Z982⟩,⟨Z1898,(R Z5659 u100 100),Z1898,Z1898⟩,⟨(R Z2766 u125 125),Z6821,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5145,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,Z5775,Z2064,Z2064⟩,⟨(R u116 Z2917 116),Z6977,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4761 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1408 28),(R Z5353 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2258,Z6030,Z2258,Z2258⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7597,(R u1 Z38 1)⟩,⟨Z883,(R Z4893 u76 76),Z883,Z883⟩,⟨Z1743,(R (R Z5499 u27 27) u91 91),Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z6744,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨Z1937,(R Z5687 u100 100),Z1937,Z1937⟩,⟨Z2825,Z6856,Z2825,Z2825⟩⟩,⟨⟨Z473,(R (R Z4350 u27 27) u91 91),Z473,Z473⟩,⟨Z1204,Z5206,Z1204,Z1204⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5802,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2962 121),Z7044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4799 u27 27) u76 76) u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5421 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6298,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3428,Z7289,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7662,(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z4946,Z908,Z908⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨Z2659,Z6766,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R Z4024 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5071,Z1079,Z1079⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨Z2854,Z6889,Z2854,Z2854⟩⟩,⟨⟨Z515,(R Z4506 u100 100),Z515,Z515⟩,⟨Z1225,Z5243,Z1225,Z1225⟩,⟨(R Z2187 u110 110),Z5850,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3047 121),Z7120,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4826 u76 76) u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1579 u27 27),(R (R Z5440 u27 27) u91 91),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u111 Z2434 111),Z6406,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3501,Z7435,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z179,Z3805,Z7771,Z179⟩,⟨Z944,Z4981,Z944,Z944⟩,⟨Z1823,Z5601,Z1823,Z1823⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6797,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R (R Z5099 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5748,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z2875,Z6923,Z2875,Z2875⟩⟩,⟨⟨(R u28 Z558 28),Z4726,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5867,Z2242,Z2242⟩,⟨(R u111 Z3254 111),Z7195,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z794,(R (R Z4846 u76 76) u100 100),Z794,Z794⟩,⟨(R u28 Z1612 28),(R (R Z5458 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2498,Z6626,Z2498,Z2498⟩,⟨Z3548,Z7473,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7496,(R u1 Z7 1)⟩,⟨(R Z805 u76 76),(R Z4852 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5463 u27 27) u91 91),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3824,Z7781,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z967 u91 91),Z4987,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),Z6805,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4144 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5117,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6932,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4745 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1291 28),(R (R Z5317 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2247,Z5970,Z2247,Z2247⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7541,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4872 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5488 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6732,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3862,Z7829,Z287⟩,⟨(R u116 Z1000 116),Z5010,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u109 Z1905 109),(R Z5665 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2800 126),Z6832,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4321 u27 27) u91 91) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5174,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),Z5780,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),Z7004,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,(R (R Z4772 u76 76) u100 100),Z653,Z653⟩,⟨(R u28 Z1413 28),Z5371,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2269,Z6110,Z2269,Z2269⟩,⟨Z3378,Z7261,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,Z7607,(R u65 Z63 65)⟩,⟨Z890,Z4904,Z890,Z890⟩,⟨Z1757,(R (R Z5504 u27 27) u91 91),Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z6751,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3978 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5041,Z1054,Z1054⟩,⟨Z1957,(R Z5695 u100 100),Z1957,Z1957⟩,⟨Z2830,Z6865,Z2830,Z2830⟩⟩,⟨⟨Z486,(R (R Z4364 u27 27) u91 91),Z486,Z486⟩,⟨Z1210,(R (R Z5213 u27 27) u91 91),Z1210,Z1210⟩,⟨Z2136,Z5839,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7059,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4804 u27 27) u76 76) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5428 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6326,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,Z7362,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7701,(R u71 (R u65 Z126 65) 71)⟩,⟨Z914,(R (R Z4956 u27 27) u91 91),Z914,Z914⟩,⟨Z1803,Z5570,Z1803,Z1803⟩,⟨(R u116 Z2697 116),Z6779,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4034 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5087,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R Z541 u76 76),Z4594,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1230,Z5270,Z1230,Z1230⟩,⟨(R u111 Z2216 111),Z5855,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3071,Z7144,Z3071,Z3071⟩⟩,⟨⟨Z761,(R Z4834 u76 76),Z761,Z761⟩,⟨Z1589,(R (R (R Z5445 u27 27) u91 91) u100 100),Z1589,Z1589⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6450,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3519,Z7453,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7508,(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R Z4857 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5468 u27 27) u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6717,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,Z7787,(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R Z4991 u100 100),Z971,Z971⟩,⟨(R Z1844 u52 52),Z5638,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2748,Z6811,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4194 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5128 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,Z5760,Z2049,Z2049⟩,⟨(R u116 Z2905 116),Z6938,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z620,(R Z4749 u76 76),Z620,Z620⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5322 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2251,Z5986,Z2251,Z2251⟩,⟨Z3328,Z7226,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7557,(R u65 Z31 65)⟩,⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨Z1715,(R (R Z5492 u27 27) u91 91),Z1715,Z1715⟩,⟨(R u116 Z2599 116),Z6736,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1008,Z5016,Z1008,Z1008⟩,⟨Z1920,(R Z5669 u100 100),Z1920,Z1920⟩,⟨(R u126 Z2809 126),Z6838,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,(R (R Z4330 u27 27) u91 91),Z436,Z436⟩,⟨Z1182,Z5183,Z1182,Z1182⟩,⟨(R Z2082 u100 100),Z5784,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2951 121),Z7012,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4781 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u28 (R Z1417 u27 27) 28),Z5381,(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨(R Z2289 u100 100),Z6134,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7623,(R u65 Z67 65)⟩,⟨Z899,Z4914,Z899,Z899⟩,⟨(R Z1761 u100 100),(R (R Z5508 u27 27) u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z6756,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3992 u27 27) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,Z5050,Z1067,Z1067⟩,⟨Z1966,(R Z5702 u100 100),Z1966,Z1966⟩,⟨Z2843,Z6874,Z2843,Z2843⟩⟩,⟨⟨(R Z490 u76 76),(R Z4478 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1217,(R (R Z5218 u27 27) u91 91),Z1217,Z1217⟩,⟨(R Z2160 u58 58),Z5843,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),Z7073,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4809 u27 27) u76 76) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R (R Z5432 u27 27) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6358,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3472,Z7400,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z156,Z3783,Z7708,Z156⟩,⟨Z921,(R (R Z4961 u27 27) u91 91),Z921,Z921⟩,⟨(R Z1814 u100 100),Z5582,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2705 116),Z6786,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4044 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R (R Z5091 u27 27) u91 91),Z1109,Z1109⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5735,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2865,Z6903,Z2865,Z2865⟩⟩,⟨⟨Z551,Z4674,Z551,Z551⟩,⟨Z1234,Z5292,Z1234,Z1234⟩,⟨(R u111 Z2222 111),Z5859,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3204 126),Z7153,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z777,(R (R Z4838 u76 76) u100 100),Z777,Z777⟩,⟨(R Z1601 u91 91),(R (R (R Z5450 u27 27) u91 91) u100 100),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u111 Z2452 111),Z6506,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3527,Z7457,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3606,Z7517,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R (R Z5472 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6722,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7799,(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R Z4998 u100 100),Z976,Z976⟩,⟨(R Z1895 u45 45),(R Z5656 u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2757,Z6817,Z2757,Z2757⟩⟩,⟨⟨Z387,(R Z4266 u100 100),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5141,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,Z5771,Z2055,Z2055⟩,⟨(R u116 Z2911 116),Z6955,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z631,(R (R Z4756 u76 76) u100 100),Z631,Z631⟩,⟨(R u28 Z1405 28),(R (R Z5326 u27 27) u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2255,Z6006,Z2255,Z2255⟩,⟨Z3352,Z7239,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z7583,Z35⟩,⟨Z877,(R Z4888 u76 76),Z877,Z877⟩,⟨Z1728,(R (R Z5496 u27 27) u91 91),Z1728,Z1728⟩,⟨Z2632,Z6741,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨(R Z1017 u92 92),Z5020,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1928,(R Z5676 u100 100),Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6851,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z456,(R (R Z4344 u27 27) u91 91),Z456,Z456⟩,⟨Z1198,(R (R Z5193 u27 27) u91 91),Z1198,Z1198⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5788,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2956 121),Z7033,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,(R Z4789 u76 76),Z683,Z683⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u100 100),Z6150,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3424,Z7278,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7656,(R u65 Z71 65)⟩,⟨Z904,Z4927,Z904,Z904⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2656,Z6760,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4010 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R Z5061 u100 100),Z1075,Z1075⟩,⟨(R Z1974 u110 110),(R Z5706 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2851,Z6886,Z2851,Z2851⟩⟩,⟨⟨Z500,(R Z4494 u100 100),Z500,Z500⟩,⟨Z1222,(R Z5235 u100 100),Z1222,Z1222⟩,⟨Z2177,Z5847,Z2177,Z2177⟩,⟨(R u57 Z3032 57),Z7087,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4814 u76 76) u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1563,(R (R Z5437 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6386,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3495,Z7423,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3789,Z7723,Z164⟩,⟨(R Z941 u27 27),(R (R Z4965 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1819,(R Z5595 u100 100),Z1819,Z1819⟩,⟨(R u116 Z2714 116),Z6793,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4062 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R (R Z5096 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2872,Z6911,Z2872,Z2872⟩⟩,⟨⟨Z555,Z4706,Z555,Z555⟩,⟨(R u121 Z1268 121),Z5296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2232 111),Z5863,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7188,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z784,(R (R Z4843 u76 76) u100 100),Z784,Z784⟩,⟨(R Z1605 u91 91),(R (R Z5454 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 Z2485 111),Z6574,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3545,Z7467,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7534,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4867 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R Z5477 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6726,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3858,Z7811,Z268⟩,⟨(R u28 Z984 28),Z5006,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1899 109),(R Z5660 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2767 u125 125),Z6824,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4317 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5148,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2070,Z5776,Z2070,Z2070⟩,⟨Z2920,Z6978,Z2920,Z2920⟩⟩,⟨⟨(R u109 Z641 109),(R Z4762 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1409 28),(R Z5356 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨Z3359,Z7257,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7598,(R u1 Z39 1)⟩,⟨Z884,(R Z4896 u76 76),Z884,Z884⟩,⟨Z1744,(R (R Z5500 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z6747,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3915 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5037,Z1046,Z1046⟩,⟨Z1951,(R Z5689 u100 100),Z1951,Z1951⟩,⟨Z2826,Z6857,Z2826,Z2826⟩⟩,⟨⟨Z476,(R (R Z4351 u27 27) u91 91),Z476,Z476⟩,⟨Z1205,(R (R Z5208 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z5807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z7046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4800 u27 27) u76 76) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5422 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6302,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3761,Z7668,(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R (R Z4952 u27 27) u91 91),Z910,Z910⟩,⟨Z1788,Z5548,Z1788,Z1788⟩,⟨Z2665,Z6767,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z5073 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5712,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨(R Z517 u27 27),(R Z4510 u100 100),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1226,Z5245,Z1226,Z1226⟩,⟨(R Z2188 u110 110),Z5851,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3055 121),Z7123,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4828 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,(R (R Z5441 u27 27) u91 91),Z1581,Z1581⟩,⟨(R u111 Z2435 111),Z6414,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3806,Z7772,(R Z188 u76 76)⟩,⟨Z947,Z4982,Z947,Z947⟩,⟨Z1825,Z5608,Z1825,Z1825⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6798,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R (R Z5100 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨Z2876,Z6924,Z2876,Z2876⟩⟩,⟨⟨(R u28 Z560 28),(R Z4733 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1280 121),(R (R Z5313 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨Z3255,Z7197,Z3255,Z3255⟩⟩,⟨⟨Z798,(R (R Z4847 u76 76) u100 100),Z798,Z798⟩,⟨Z1614,(R (R Z5459 u27 27) u91 91),Z1614,Z1614⟩,⟨(R (R Z2506 u110 110) u128 128),Z6630,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3550,Z7479,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39595 ok39595)
