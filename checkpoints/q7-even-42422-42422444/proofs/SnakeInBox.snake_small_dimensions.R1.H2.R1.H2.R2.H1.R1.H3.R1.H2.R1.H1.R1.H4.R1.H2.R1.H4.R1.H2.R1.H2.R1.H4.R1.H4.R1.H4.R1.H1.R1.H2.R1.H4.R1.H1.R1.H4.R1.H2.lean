import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s15574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117012566570106970) (lf 155653) (lf 155653)) (node (lf 15369609413) (lf 1044931877553127472) (lf 15369609413) (lf 15369609413)) (lf 15973834978) (lf 102264782405656)) (node (node (lf 1253401) (lf 9150666053121420951658) (lf 1253401) (lf 1253401)) (lf 5704933443) (lf 1108019663920054450) (lf 126456320278586)) (node (node (lf 123705863938201) (lf 87963749056524) (lf 123705863938201) (lf 123705863938201)) (lf 9150593986187843240088) (lf 3260687) (lf 8043699234030272217112)) (node (node (lf 3959857203) (lf 1071944679626637338) (lf 3959857203) (lf 3959857203)) (lf 7181475939) (lf 3424597) (lf 8043618180232095678508))) (node (node (node (lf 1245321) (lf 9150593969139103825978) (lf 1245321) (lf 1245321)) (lf 14027366537) (lf 16175177957) (lf 119857237147676)) (node (node (lf 119307280507017) (lf 5903624711100845686792) (lf 119307280507017) (lf 119307280507017)) (lf 9003002018649834291348) (lf 2023655) (lf 125358553464916)) (node (node (lf 1368103) (lf 114354578604044) (lf 1368103) (lf 1368103)) (lf 6241869909) (lf 3440925) (lf 6641602571436743295004)) (node (node (lf 105015642742935) (lf 127550328750106) (lf 105015642742935) (lf 105015642742935)) (lf 9003056068993060733092) (lf 3490145) (lf 8043618184630142189620))) (node (node (node (lf 1543675923) (lf 9150611993433217990732) (lf 1543675923) (lf 1543675923)) (lf 1679437) (lf 1974385) (lf 126455380754476)) (node (node (lf 15944730714125) (lf 855758700957646856) (lf 15944730714125) (lf 15944730714125)) (lf 9076798002144061571222) (lf 1007709) (lf 126458870415456)) (node (node (lf 58827831877675) (lf 7305631310497920057364) (lf 58827831877675) (lf 58827831877675)) (lf 14832804045) (lf 3457325) (lf 1026920781068402716)) (node (node (lf 94905178124558541550600218) (lf 8560036937906308562980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870068535266164902) (lf 3285391) (lf 8486466143189543338036))) (node (node (node (lf 117108525703317) (lf 8412724221582542372950) (lf 117108525703317) (lf 117108525703317)) (lf 5302214727) (lf 974947) (lf 12483739706)) (node (node (lf 2214846487) (lf 891794094777597964) (lf 2214846487) (lf 2214846487)) (lf 14564384981) (lf 3293443) (lf 8486204919017992585240)) (node (node (lf 130304007577765) (lf 82468338352150) (lf 130304007577765) (lf 130304007577765)) (lf 53332690018337) (lf 3457347) (lf 8265123215508996046876)) (node (node (lf 1564859) (lf 1044926379994988582) (lf 1564859) (lf 1564859)) (lf 16712016103) (lf 3187075) (lf 1080966177365033018)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080989267109216356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1630279) (lf 1044939574134521918) (lf 1630279) (lf 1630279)) (lf 7315742797) (lf 123155503644696)) (node (node (lf 1677910025) (lf 81372115451924) (lf 1677910025) (lf 1677910025)) (lf 14698602707) (lf 958517) (lf 116561923440716)) (node (node (lf 2885984291) (lf 999889283538255884) (lf 2885984291) (lf 2885984291)) (lf 50033349713947) (lf 3227925) (lf 8265096191712208519192)) (node (node (lf 12550840499) (lf 91264431472666) (lf 12550840499) (lf 12550840499)) (lf 6913024067) (lf 3359063) (lf 8412724198492798189612))) (node (node (node (lf 9887652997286160605188) (lf 8855491099955487916090) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15638143113) (lf 15906676909) (lf 128653330300956)) (node (node (lf 972865490711134356) (lf 720650709317664776) (lf 972865490711134356) (lf 972865490711134356)) (lf 103367511432038939215151126) (lf 16577781943) (lf 136353669906516)) (node (node (lf 15436529831) (lf 5903633724897170210836) (lf 15436529831) (lf 15436529831)) (lf 6510321741) (lf 3211553) (lf 7527082315773431414812)) (node (node (lf 1107986125593821334) (lf 87965896622112) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 61029942616103) (lf 3424613) (lf 8855274923874838855732))) (node (node (node (lf 1220629) (lf 8265105231896812109908) (lf 1220629) (lf 1220629)) (lf 44535388872717) (lf 13577312605488510795824) (lf 12215287860)) (node (node (lf 18143888187405) (lf 999873890375778312) (lf 18143888187405) (lf 18143888187405)) (lf 1777753) (lf 2007277) (lf 126459138850916)) (node (node (lf 10994736881380318601250) (lf 8191075026037589147668) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1826911) (lf 3522869) (lf 9150422815860589019164)) (node (node (lf 1556667) (lf 936838887815856164) (lf 1556667) (lf 1556667)) (lf 7047274597) (lf 3482023) (lf 8486511179185817124916))) (node (node (node (lf 116558702772373) (lf 9150612001129799385178) (lf 116558702772373) (lf 116558702772373)) (lf 1712209) (lf 1007699) (lf 14631223386)) (node (node (lf 6375596059) (lf 1044916484389896204) (lf 6375596059) (lf 6375596059)) (lf 136904298930391) (lf 3514795) (lf 7822230218754297856024)) (node (node (lf 129754184655012) (lf 792716002755739670) (lf 129754184655012) (lf 129754184655012)) (lf 12986944728738600517664) (lf 3227975) (lf 8855464061865049227292)) (node (node (lf 1556640) (lf 1044931877552914474) (lf 1556640) (lf 1556640)) (lf 16712081641) (lf 3416479) (lf 1117004869988712524)))) (node (node (node (node (lf 4630618117) (lf 7896125300132025040954) (lf 4630618117) (lf 4630618117)) (node (lf 15503909063) (lf 999913472794427466) (lf 15503909063) (lf 15503909063)) (lf 7584194605) (lf 131951596797976)) (node (node (lf 2214797321) (lf 122053643190298) (lf 2214797321) (lf 2214797321)) (lf 102762974726248130400632852) (lf 2007221) (lf 125358016593996)) (node (node (lf 6778363941) (lf 96760244813836) (lf 6778363941) (lf 6778363941)) (lf 104576584816600607743361050) (lf 3227927) (lf 8265105198911463276568)) (node (node (lf 4094074917) (lf 4966400026) (lf 4094074917) (lf 4094074917)) (lf 128658297356515) (lf 3440987) (lf 918834391621926964))) (node (node (node (lf 9961593105864873607174) (lf 8412670172889455689804) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044953874766020744) (lf 62129856929839) (lf 12215222316)) (node (node (lf 50031738740763) (lf 747672307753074696) (lf 50031738740763) (lf 50031738740763)) (lf 122610110881943) (lf 13872496543863466164312) (lf 136353804124246)) (node (node (lf 860199) (lf 81366679240724) (lf 860199) (lf 860199)) (lf 6241755165) (lf 3227943) (lf 8486313007608072929308)) (node (node (lf 8120606745) (lf 891800692116209696) (lf 8120606745) (lf 8120606745)) (lf 128108608643239) (lf 3359079) (lf 8265060178308352278580))) (node (node (node (lf 46731190542357) (lf 8855419056655101018196) (lf 46731190542357) (lf 46731190542357)) (lf 120960239378628) (lf 132507192074449) (lf 117659824472116)) (node (node (lf 85837127663780156267462668) (lf 81365605449740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 66526963769431) (lf 16040845503) (lf 128658296356966)) (node (node (lf 26941055131661) (lf 747678906970325012) (lf 26941055131661) (lf 26941055131661)) (lf 105784551419033653416149022) (lf 3522875) (lf 7896161312436369653788)) (node (node (lf 4094124061) (lf 1044926379994726438) (lf 4094124061) (lf 4094124061)) (lf 66528037642341) (lf 3473779) (lf 8634112153373526245428))) (node (node (node (lf 10256524826167014998022) (lf 9150666047623862812768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15101206733) (lf 111830139851395718072385586) (lf 15704965226)) (node (node (lf 18144022470681) (lf 87963077918732) (lf 18144022470681) (lf 18144022470681)) (lf 136903762043033) (lf 3195149) (lf 8855247886883911794712)) (node (node (lf 4228243499) (lf 936831191234461718) (lf 4228243499) (lf 4228243499)) (lf 123710025179297) (lf 3457357) (lf 6862999537914772619308)) (node (node (lf 5033746499) (lf 118753161986090) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 3539325) (lf 1026937275487649876)))) (node (node (node (node (lf 319495) (lf 8855392020763685584954) (lf 319495) (lf 319495)) (lf 13356277897) (lf 16175177963) (lf 12215091228)) (node (node (lf 84122774184073) (lf 122053643190346) (lf 84122774184073) (lf 84122774184073)) (lf 121510330671253) (lf 2040055) (lf 136353133035596)) (node (node (lf 12081004709) (lf 1044931877552914444) (lf 12081004709) (lf 12081004709)) (lf 14765744338) (lf 3195163) (lf 8855464059666025971736)) (node (node (lf 134152566751380) (lf 108856617779226) (lf 134152566751380) (lf 134152566751380)) (lf 107598678076771388835266596) (lf 3318163) (lf 1026920782679015476))) (node (node (node (lf 5435957261) (lf 9150566957436944203852) (lf 5435957261) (lf 5435957261)) (lf 58829979639883) (lf 16175194347) (lf 117659287601196)) (node (node (lf 1286173) (lf 891787497708011528) (lf 1286173) (lf 1286173)) (lf 135804653068487) (lf 1121531563521933528) (lf 128657491050586)) (node (node (lf 401417) (lf 936830091722440724) (lf 401417) (lf 401417)) (lf 14832853149) (lf 3244331) (lf 954863187030343708)) (node (node (lf 34638576050203) (lf 1044923081460105248) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941351) (lf 3391851) (lf 8265096207105371308084))) (node (node (node (lf 46732801187861) (lf 9150611997831264501844) (lf 46732801187861) (lf 46732801187861)) (lf 5436465227) (lf 1085498367919587536) (lf 126455917625396)) (node (node (lf 14765260957) (lf 81366679191564) (lf 14765260957) (lf 14765260957)) (lf 53332287332377) (lf 15973728446) (lf 136355146301546)) (node (node (lf 26941055082509) (lf 936830091722833940) (lf 26941055082509) (lf 26941055082509)) (lf 14967070935) (lf 3277119) (lf 8855392004271011168284)) (node (node (lf 1564735) (lf 855775193632063526) (lf 1564735) (lf 1564735)) (lf 13282196226605860044900) (lf 3424633) (lf 963872587053187130))) (node (node (node (lf 118209782161559) (lf 9150639028225121796196) (lf 118209782161559) (lf 118209782161559)) (lf 131956429430988) (lf 2023603) (lf 116560715481146)) (node (node (lf 87046200935750735069642768) (lf 108856348983308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14564368537) (lf 3326221) (lf 1008906382290452504)) (node (node (lf 7583703085) (lf 87963749056538) (lf 7583703085) (lf 7583703085)) (lf 1013431976446263456) (lf 3260753) (lf 8264952087519248678956)) (node (node (lf 55531042086981) (lf 882802288954474544) (lf 55531042086981) (lf 55531042086981)) (lf 109412288167125515646877738) (lf 85772107743256) (lf 1026938374999277654))))) (node (node (node (node (node (lf 286725) (lf 1026943872557416544) (lf 286725) (lf 286725)) (node (lf 15369674949) (lf 882809985535868990) (lf 15369674949) (lf 15369674949)) (lf 1941613) (lf 112160387203096)) (node (node (lf 18143619768341) (lf 74774643032072) (lf 18143619768341) (lf 18143619768341)) (lf 6107619411) (lf 991349) (lf 128655343566906)) (node (node (lf 15100813469) (lf 891800691847462924) (lf 15100813469) (lf 15100813469)) (lf 1794139) (lf 3293455) (lf 8855355973274968883224)) (node (node (lf 3959840803) (lf 90162772344858) (lf 3959840803) (lf 3959840803)) (lf 6778806339) (lf 3473749) (lf 8412634126500250615852))) (node (node (node (lf 24740957921293) (lf 8634103149472806371386) (lf 24740957921293) (lf 24740957921293)) (lf 15637979273) (lf 16175177933) (lf 123155772080156)) (node (node (lf 88520954912905) (lf 666607516607741960) (lf 88520954912905) (lf 88520954912905)) (lf 1761367) (lf 2023639) (lf 126458065109076)) (node (node (lf 10847144907794593103878) (lf 118753161986060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6241869901) (lf 3490077) (lf 6862963500321660567580)) (node (node (lf 855784546461073558) (lf 1071984262045827098) (lf 855784546461073558) (lf 855784546461073558)) (lf 9003074085041038983332) (lf 3514795) (lf 8264979113515059462196))) (node (node (node (lf 1812111379) (lf 8855491109851092566092) (lf 1812111379) (lf 1812111379)) (lf 44535388921925) (lf 62129856913457) (lf 128654404042796)) (node (node (lf 33537051025429) (lf 891787497976676360) (lf 33537051025429) (lf 33537051025429)) (lf 9076770979996205891734) (lf 892989) (lf 128657893703776)) (node (node (lf 58827831894059) (lf 720657309206052884) (lf 58827831894059) (lf 58827831894059)) (lf 14832803997) (lf 3522861) (lf 1053942378832674844)) (node (node (lf 94905178115550791936065562) (lf 1044925280483098660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9076870067985174806694) (lf 3408241) (lf 8855401024664405458996))) (node (node (node (lf 117110136316053) (lf 8855446079352376918102) (lf 117110136316053) (lf 117110136316053)) (lf 6375989323) (lf 974931) (lf 13691699276)) (node (node (lf 4228128799) (lf 81368826675212) (lf 4228128799) (lf 4228128799)) (lf 136903762043093) (lf 3318163) (lf 6641602569237720039448)) (node (node (lf 11812577444) (lf 720658408717680662) (lf 11812577444) (lf 11812577444)) (lf 53332689952801) (lf 3178821) (lf 8855419025868775440412)) (node (node (lf 1564855) (lf 882802288551657514) (lf 1564855) (lf 1564855)) (lf 136905372803301) (lf 3219847) (lf 1008918478931624012)))) (node (node (node (node (lf 872488965) (lf 1117018064128245860) (lf 872488965) (lf 872488965)) (node (lf 56630151012419) (lf 1071961172301398078) (lf 56630151012419) (lf 56630151012419)) (lf 7315742765) (lf 125354526933016)) (node (node (lf 5972893719) (lf 7852081178) (lf 5972893719) (lf 5972893719)) (lf 119861130461395) (lf 2040053) (lf 117661435084876)) (node (node (lf 2886000675) (lf 1044925280483049484) (lf 2886000675) (lf 2886000675)) (lf 104576584825608357357961290) (lf 3277077) (lf 8486457120597125791768)) (node (node (lf 12550856883) (lf 972868784883023898) (lf 12550856883) (lf 12550856883)) (lf 15504023779) (lf 3424599) (lf 8634103141776224976940))) (node (node (node (lf 9887797112474236461060) (lf 9150639005135377612858) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044953874766020804) (lf 15906480301) (lf 131951865233436)) (node (node (lf 972861642219094152) (lf 74771756957704) (lf 972861642219094152) (lf 972861642219094152)) (lf 103367511432038389123694614) (lf 16577650871) (lf 123159664394326)) (node (node (lf 319525) (lf 675621312932266004) (lf 319525) (lf 319525)) (lf 6510321693) (lf 3244321) (lf 7822230220953321111580)) (node (node (lf 1107989974220062870) (lf 792721500313878560) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 57731273252903) (lf 3457381) (lf 7822338320538517733428))) (node (node (node (lf 29139004465171) (lf 8855401042256591503444) (lf 29139004465171) (lf 29139004465171)) (lf 100344827939109294114947140) (lf 13577312604388730732592) (lf 102266661453876)) (node (node (lf 33537319477269) (lf 1044909887320571912) (lf 33537319477269) (lf 33537319477269)) (lf 53332287348821) (lf 2007261) (lf 128658162139236)) (node (node (lf 1417261) (lf 738671705568083988) (lf 1417261) (lf 1417261)) (lf 53332690034775) (lf 3277113) (lf 7822338307344378200092)) (node (node (lf 1532082) (lf 1044925280483360804) (lf 1532082) (lf 1532082)) (lf 66528037642343) (lf 3359091) (lf 8855446060660679245876))) (node (node (node (lf 116560313385109) (lf 9150666044325327929434) (lf 116560313385109) (lf 116560313385109)) (lf 62128917192781) (lf 811091) (lf 15033876576)) (node (node (lf 4228112407) (lf 1071938082556772364) (lf 4228112407) (lf 4228112407)) (lf 123709622509721) (lf 3178761) (lf 7896017195049270280216)) (node (node (lf 3288719403) (lf 855766397539041302) (lf 3288719403) (lf 3288719403)) (lf 12986944728738600452128) (lf 3260743) (lf 9150611967044938924060)) (node (node (lf 1441952) (lf 107757106135082) (lf 1441952) (lf 1441952)) (lf 1117024664621465828) (lf 3441021) (lf 963886880704348244)))) (node (node (node (node (lf 4630683653) (lf 8855355991966666555450) (lf 4630683653) (lf 4630683653)) (node (lf 15436792007) (lf 999917870841004106) (lf 15436792007) (lf 15436792007)) (lf 7315693645) (lf 136349643374616)) (node (node (lf 5972959257) (lf 1044925281758674980) (lf 5972959257) (lf 5972959257)) (lf 102762974726246480931749908) (lf 2023543) (lf 128656551526476)) (node (node (lf 6778429477) (lf 4966400012) (lf 6778429477) (lf 6778429477)) (lf 122060556427474) (lf 3277079) (lf 9150548914451132366872)) (node (node (lf 93091568025196665124454420) (lf 96761989693466) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1876069) (lf 3473755) (lf 954863188640956468))) (node (node (node (lf 1140957193) (lf 9150539935839179931724) (lf 1140957193) (lf 1140957193)) (lf 1044953874766004360) (lf 61030076833871) (lf 102266124582956)) (node (node (lf 10404224882845128286226) (lf 747672309900558344) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 119311441649815) (lf 1121531563521933528) (lf 123159932829786)) (node (node (lf 7046750217) (lf 882786895388688404) (lf 7046750217) (lf 7046750217)) (lf 15101305051) (lf 3309863) (lf 8855247889082935050268)) (node (node (lf 991257) (lf 936836688792600608) (lf 991257) (lf 991257)) (lf 131407277777063) (lf 3408231) (lf 8412634130898297126964))) (node (node (node (lf 46732801155093) (lf 9150566961834990714964) (lf 46732801155093) (lf 46732801155093)) (lf 129756332400836) (lf 132507192074417) (lf 119858847760436)) (node (node (lf 85837127663781805736230924) (lf 720657306387382284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 53332287348761) (lf 16510730462) (lf 131956831289446)) (node (node (lf 24741897609229) (lf 81368826855444) (lf 24741897609229) (lf 24741897609229)) (lf 123710025195735) (lf 3162431) (lf 8043735265026314502172)) (node (node (lf 4094074925) (lf 792724798848761894) (lf 4094074925) (lf 4094074925)) (lf 7584161893) (lf 3252619) (lf 8855473082258443518004))) (node (node (node (lf 84023517438318590189256710) (lf 8855473108646722584676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16174948557) (lf 2007251) (lf 16107618416)) (node (node (lf 18143888220177) (lf 90162369609740) (lf 18143888220177) (lf 18143888220177)) (lf 15101272277) (lf 3244301) (lf 918834389742878744)) (node (node (lf 7449468971) (lf 1044917583901966358) (lf 7449468971) (lf 7449468971)) (lf 123709890896033) (lf 3490125) (lf 7527082324569524437036)) (node (node (lf 97322144410151951708749891) (lf 127550328750122) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 109412288176133265261609034) (lf 3383707) (lf 1053958873251922004)))) (node (node (node (node (lf 581639) (lf 9150539925943575281722) (lf 581639) (lf 581639)) (lf 14564335815) (lf 15906726117) (lf 102265050841116)) (node (node (lf 119307280507029) (lf 666607512983797768) (lf 119307280507029) (lf 119307280507029)) (lf 9003002018649834406084) (lf 16712130791) (lf 117661971955796)) (node (node (lf 15302230181) (lf 104458571202572) (lf 15302230181) (lf 15302230181)) (lf 14899962066) (lf 3244315) (lf 9150611964845915668504)) (node (node (lf 1098977826827436180) (lf 114354578604058) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 107598678076773038304034852) (lf 3408225) (lf 1035927981933772852))) (node (node (node (lf 5435957257) (lf 9150593979034708475980) (lf 5435957257) (lf 5435957257)) (lf 58829979607107) (lf 16175194343) (lf 119858310889516)) (node (node (lf 18143888236565) (lf 74771757088776) (lf 18143888236565) (lf 18143888236565)) (lf 122609976533143) (lf 1007723) (lf 131956025983066)) (node (node (lf 860209) (lf 972858889278275604) (lf 860209) (lf 860209)) (lf 15101305045) (lf 3260715) (lf 963870386285101084)) (node (node (lf 32439015923739) (lf 747687700915863588) (lf 32439015923739) (lf 32439015923739)) (lf 131407143297191) (lf 3441003) (lf 8486457135990288580660))) (node (node (node (lf 83417800140907063963435012) (lf 9150639019429028773972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 5436465223) (lf 1085497268139327664) (lf 128654940913716)) (node (node (lf 14765236372) (lf 792714901499052044) (lf 14765236372) (lf 14765236372)) (lf 66526426865689) (lf 3162371) (lf 136355548954736)) (node (node (lf 90673421238059478307651620) (lf 8560262109091584475156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123160269373654) (lf 3309887) (lf 9150539909450900865052)) (node (node (lf 1432179320012783646) (lf 891803990651093030) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 132506789404901) (lf 3449251) (lf 981886985562701882))) (node (node (node (lf 12215058583) (lf 9150666049822886068324) (lf 12215058583) (lf 12215058583)) (lf 1728595) (lf 1859795) (lf 119859250413626)) (node (node (lf 10625756950164884652048) (lf 4966268940) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16711950553) (lf 3162383) (lf 1026920780799967256)) (node (node (lf 16174686381) (lf 891800691847462938) (lf 16174686381) (lf 16174686381)) (lf 1013430876934635680) (lf 3342673) (lf 8486313016404165951532)) (node (node (lf 55531042021381) (lf 891809488209231920) (lf 55531042021381) (lf 55531042021381)) (lf 130857723322594) (lf 94568200896536) (lf 1080981570527821910))))) (node (node (node (node (node (lf 286739) (lf 1053965470321688672) (lf 286739) (lf 286739)) (node (lf 125908377247941) (lf 936853181467017278) (lf 125908377247941) (lf 125908377247941)) (lf 7584194667) (lf 116558433779736)) (node (node (lf 1677910037) (lf 74775045685256) (lf 1677910037) (lf 1677910037)) (lf 14430150867) (lf 958565) (lf 131953878499386)) (node (node (lf 15100813465) (lf 87965896540172) (lf 15100813465) (lf 15100813465)) (lf 51133398212635) (lf 3326223) (lf 9150503878454858579992)) (node (node (lf 3959840787) (lf 792723697592205338) (lf 3959840787) (lf 3959840787)) (lf 6778806307) (lf 3490133) (lf 8633995055385167888428))) (node (node (node (lf 24740957888517) (lf 8855464078357723643962) (lf 24740957888517) (lf 24740957888517)) (lf 15638143185) (lf 16175177901) (lf 125354795368476)) (node (node (lf 119307280490633) (lf 5903633718300100444168) (lf 119307280490633) (lf 119307280490633)) (lf 48934106488855) (lf 2023607) (lf 128657088397396)) (node (node (lf 1491111) (lf 122052099522572) (lf 1491111) (lf 1491111)) (lf 6241869853) (lf 3522845) (lf 819754098697338908)) (node (node (lf 1107989974220161190) (lf 738678304785334304) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1892455) (lf 3375461) (lf 8486340042399976734772))) (node (node (node (lf 1812127763) (lf 9150639015030982262860) (lf 1812127763) (lf 1812127763)) (lf 44535388921869) (lf 13577312605488510992464) (lf 131952938975276)) (node (node (lf 33537051025421) (lf 936823494653067272) (lf 33537051025421) (lf 33537051025421)) (lf 9076798002144061472918) (lf 761917) (lf 131956428636256)) (node (node (lf 10994736874783114616866) (lf 7674566191972782178324) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832738461) (lf 3375413) (lf 1080963976596946972)) (node (node (lf 12752216242) (lf 8191147092427720228900) (lf 12752216242) (lf 12752216242)) (lf 1908841) (lf 3441009) (lf 8855419039062914973748))) (node (node (node (lf 117110136348821) (lf 9150593984532266614870) (lf 117110136348821) (lf 117110136348821)) (lf 6375989319) (lf 974899) (lf 14228570196)) (node (node (lf 2080595991) (lf 936830091722391564) (lf 2080595991) (lf 2080595991)) (lf 119311441764505) (lf 3350935) (lf 6862999526919656341528)) (node (node (lf 15839133869) (lf 747680006481952790) (lf 15839133869) (lf 15839133869)) (lf 53332287299617) (lf 3227973) (lf 9150566931048665137180)) (node (node (lf 12819243169) (lf 96761989693482) (lf 12819243169) (lf 12819243169)) (lf 16175145189) (lf 3375485) (lf 1053954475205410892)))) (node (node (node (node (lf 1409392645) (lf 1080992565644099690) (lf 1409392645) (lf 1409392645)) (node (lf 12027664488512300269574) (lf 999906875724611652) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584194661) (lf 126454038577176)) (node (node (lf 2214797333) (lf 7852343322) (lf 2214797333) (lf 2214797333)) (lf 48933972254741) (lf 2007269) (lf 119860458373196)) (node (node (lf 1351717) (lf 91264431472652) (lf 1351717) (lf 1351717)) (lf 104576584825608357357961242) (lf 3162391) (lf 8855392002071987912728)) (node (node (lf 102266796671155) (lf 1044926379994693658) (lf 102266796671155) (lf 102266796671155)) (lf 15772459235) (lf 3359067) (lf 8855464070661142249516))) (node (node (node (lf 9887797121270329483268) (lf 9150666026733141884986) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 972891882010476680) (lf 1957999) (lf 136349911810076)) (node (node (lf 972865490711134344) (lf 972852292208508936) (lf 972865490711134344) (lf 972865490711134344)) (lf 119311441748167) (lf 2039929) (lf 125358687682646)) (node (node (lf 401447) (lf 720657306387431444) (lf 401447) (lf 401447)) (lf 6241820749) (lf 3277089) (lf 8043591149838238384156)) (node (node (lf 434201) (lf 855771895097180192) (lf 434201) (lf 434201)) (lf 61029808136231) (lf 3506533) (lf 7896125296833490157620))) (node (node (node (lf 46731190509587) (lf 9150548947436481200212) (lf 46731190509587) (lf 46731190509587)) (lf 100344827939109294114947084) (lf 132507192107217) (lf 112162266251316)) (node (node (lf 85837127663781805736280084) (lf 1071931485487448072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66526426882133) (lf 1941725) (lf 131956697071716)) (node (node (lf 26941055131685) (lf 6493992585651732906004) (lf 26941055131685) (lf 26941055131685)) (lf 53332690034767) (lf 3309881) (lf 8265060165114212745244)) (node (node (lf 4094124085) (lf 1071946878650236964) (lf 4094124085) (lf 4094124085)) (lf 7584161895) (lf 3391859) (lf 8855464075059188760628))) (node (node (node (lf 116560313417877) (lf 9150612004428334268512) (lf 116560313417877) (lf 116560313417877)) (lf 12396716473473078771788) (lf 811059) (lf 15302312036)) (node (node (lf 6375596055) (lf 82465117093900) (lf 6375596055) (lf 6375596055)) (lf 16711885015) (lf 3227913) (lf 8264952076524132401176)) (node (node (lf 4228259887) (lf 882787995303313430) (lf 4228259887) (lf 4228259887)) (lf 12986944727638820388896) (lf 3342663) (lf 8855491083462813499420)) (node (node (lf 4765294659) (lf 108856617779242) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 3473789) (lf 981901279213862996)))) (node (node (node (node (lf 73735) (lf 9150503897146556252218) (lf 73735) (lf 73735)) (node (lf 14027382981) (lf 1071984262045827146) (lf 14027382981) (lf 14027382981)) (lf 7315693613) (lf 94568469331996)) (node (node (lf 5972893705) (lf 1044926381270302758) (lf 5972893705) (lf 5972893705)) (lf 121510330785989) (lf 8121147495) (lf 131955086458956)) (node (node (lf 55528894341157) (lf 127550328487948) (lf 55528894341157) (lf 55528894341157)) (lf 122060556427474) (lf 3293463) (lf 9150566928849641881624)) (node (node (lf 99517816152213) (lf 104458571202586) (lf 99517816152213) (lf 99517816152213)) (lf 107598678076773038304280644) (lf 3490139) (lf 963870387895713844))) (node (node (node (lf 2214731789) (lf 8412679180088710447180) (lf 2214731789) (lf 2214731789)) (lf 50032947060803) (lf 61030076833839) (lf 112161729380396)) (node (node (lf 10404368998033204142098) (lf 7969741112153366380552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 122609976631495) (lf 136905708437736) (lf 125358956118106)) (node (node (lf 401445) (lf 891794094777647124) (lf 401445) (lf 401445)) (lf 14832853205) (lf 3162411) (lf 837769596718497820)) (node (node (lf 171531867422744) (lf 972865486348435488) (lf 171531867422744) (lf 171531867422744)) (lf 128108608413863) (lf 3260777) (lf 8855355988668131672116))) (node (node (node (lf 29139004465157) (lf 8855446078252865290324) (lf 29139004465157) (lf 29139004465157)) (lf 129757137731789) (lf 132507191877809) (lf 123157382692916)) (node (node (lf 121506840682645) (lf 738671705165299724) (lf 121506840682645) (lf 121506840682645)) (lf 66526426882073) (lf 16510730430) (lf 136354877866086)) (node (node (lf 33538124898317) (lf 792714903244111892) (lf 33538124898317) (lf 33538124898317)) (lf 15101321435) (lf 3211583) (lf 8265096193911231774748)) (node (node (lf 4094074909) (lf 7969786164642314584102) (lf 4094074909) (lf 4094074909)) (lf 8121032805) (lf 3375481) (lf 918836590779400250))) (node (node (node (lf 10256777027746147745798) (lf 9150621013826612281444) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 132506252353741) (lf 2023651) (lf 16644489336)) (node (node (lf 53328528777241) (lf 2818785292) (lf 53328528777241) (lf 53328528777241)) (lf 123709622493337) (lf 3260685) (lf 954863186761908248)) (node (node (lf 4228243495) (lf 738678302235164698) (lf 4228243495) (lf 4228243495)) (lf 1013431976714764496) (lf 3178833) (lf 7896017206044386557996)) (node (node (lf 1613893) (lf 999917870841004074) (lf 1613893) (lf 1613893)) (lf 109412288176133265261609002) (lf 1490951) (lf 1117009268035223636)))) (node (node (node (node (lf 1677860873) (lf 8634058113476532584506) (lf 1677860873) (lf 1677860873)) (lf 14027382921) (lf 15906726093) (lf 112160655638556)) (node (node (lf 88520954929289) (lf 74771756843016) (lf 88520954929289) (lf 88520954929289)) (lf 9003002018649834406036) (lf 16712130775) (lf 119860995244116)) (node (node (lf 15302295717) (lf 107757106135052) (lf 15302295717) (lf 15302295717)) (lf 1810525) (lf 3277083) (lf 9150638986443679940632)) (node (node (lf 134152566636692) (lf 118753161986074) (lf 134152566636692) (lf 134152566636692)) (lf 9003074085041039229124) (lf 3440993) (lf 1080963978207559732))) (node (node (node (lf 3288604689) (lf 8634103159368411021388) (lf 3288604689) (lf 3288604689)) (lf 12175328513094859710530) (lf 16040943847) (lf 123156845821996)) (node (node (lf 18143888236557) (lf 792708306174345224) (lf 18143888236557) (lf 18143888236557)) (lf 9076798002144061571270) (lf 1007707) (lf 136354072559706)) (node (node (lf 860169) (lf 6051252713483388846100) (lf 860169) (lf 860169)) (lf 15101305037) (lf 3309867) (lf 981884784794615836)) (node (node (lf 94905178124558541550665770) (lf 6494001601647080685604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8781695141208057757862) (lf 3457387) (lf 8855392017465150701620))) (node (node (node (lf 83418980732527781374738436) (lf 9150666041026793046100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 6376005711) (lf 974965) (lf 131953475846196)) (node (node (lf 120957017759892) (lf 855765297221763084) (lf 120957017759892) (lf 120957017759892)) (lf 66526963769369) (lf 3195139) (lf 7822122132363240767512)) (node (node (lf 90673421238057828838834188) (lf 720658405899059222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1843297) (lf 3350935) (lf 8043744272225569259548)) (node (node (lf 174826577051678) (lf 972868784883318822) (lf 174826577051678) (lf 174826577051678)) (lf 136904835916005) (lf 3473785) (lf 1008908583326974010))) (node (node (node (lf 14362542231) (lf 9150639029324633423974) (lf 14362542231) (lf 14362542231)) (lf 5839167571) (lf 1859763) (lf 123157785346106)) (node (node (lf 10625756950164884619280) (lf 118753161592844) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 15101272217) (lf 3211535) (lf 1116992773347541016)) (node (node (lf 16107577516) (lf 87965896540186) (lf 16107577516) (lf 16107577516)) (lf 1859683) (lf 3375445) (lf 8855247897879028072492)) (node (node (lf 11953868503918561476612) (lf 936845484885622832) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15973843179) (lf 98966247473176) (lf 1117010367546851414))))) (node (node (node (node (node (lf 548899) (lf 1053967669344944228) (lf 548899) (lf 548899)) (node (lf 125358554316997) (lf 972881979022852158) (lf 125358554316997) (lf 125358554316997)) (lf 7315742821) (lf 119856968712216)) (node (node (lf 2214797335) (lf 127551604064268) (lf 2214797335) (lf 2214797335)) (lf 14698586323) (lf 958549) (lf 136351925076026)) (node (node (lf 123156108116120) (lf 972865486348091404) (lf 123156108116120) (lf 123156108116120)) (lf 52232909840411) (lf 3195157) (lf 7896161310237346398232)) (node (node (lf 12282405043) (lf 999889283538255898) (lf 12282405043) (lf 12282405043)) (lf 7181492323) (lf 3539285) (lf 8855355984270085161004))) (node (node (node (lf 42334217805837) (lf 9150611983537613340730) (lf 42334217805837) (lf 42334217805837)) (lf 15638077577) (lf 15906676941) (lf 126454307012636)) (node (node (lf 720660063086346376) (lf 675614715862499336) (lf 720660063086346376) (lf 720660063086346376)) (lf 103367511432038939215151174) (lf 16577781975) (lf 131955623329876)) (node (node (lf 1884327) (lf 127550328750092) (lf 1884327) (lf 1884327)) (lf 6510321749) (lf 3178785) (lf 6862999529118679597084)) (node (node (lf 1107989974220161174) (lf 747685504040091680) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 65428391796839) (lf 3391845) (lf 8633913994989921583156))) (node (node (node (lf 5570256915) (lf 9150666036628746534988) (lf 5570256915) (lf 5570256915)) (lf 42336231399437) (lf 13577312605488510992432) (lf 136350985551916)) (node (node (lf 51129237069837) (lf 972852292208902152) (lf 51129237069837) (lf 51129237069837)) (lf 9076798001593970114710) (lf 14020074998952721350716) (lf 136354475212896)) (node (node (lf 10994736881380318609451) (lf 7969714097152671875092) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8265136760400524181660) (lf 3424565) (lf 8855274910680699322396)) (node (node (lf 12752216242) (lf 8560081973902582349860) (lf 12752216242) (lf 12752216242)) (lf 66527500755045) (lf 3457393) (lf 8412724202890844700724))) (node (node (node (lf 98966516727957) (lf 9150593986731289870426) (lf 98966516727957) (lf 98966516727957)) (lf 7449731143) (lf 1007715) (lf 14362787926)) (node (node (lf 4228112411) (lf 972858889278226444) (lf 4228112411) (lf 4228112411)) (lf 15101272279) (lf 3482023) (lf 7527082313574408159256)) (node (node (lf 15839109284) (lf 8560036930209727168534) (lf 15839109284) (lf 15839109284)) (lf 12986944728738600517712) (lf 3211591) (lf 9150593952646429409308)) (node (node (lf 1556656) (lf 936845484885409834) (lf 1556656) (lf 1556656)) (lf 16712016101) (lf 3391869) (lf 1080976072969683020)))) (node (node (node (node (lf 2483134469) (lf 1117021362663129194) (lf 2483134469) (lf 2483134469)) (node (lf 12027736546106338197510) (lf 972891874627551306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584194637) (lf 128653061865496)) (node (node (lf 1677893641) (lf 8254996506) (lf 1677893641) (lf 1677893641)) (lf 102762974726248130400632900) (lf 2007253) (lf 123158993305676)) (node (node (lf 3557138469) (lf 1044926379994693644) (lf 3557138469) (lf 3557138469)) (lf 104576584825608357357895706) (lf 3211543) (lf 9150539907251877609496)) (node (node (lf 1482805) (lf 104457765732378) (lf 1482805) (lf 1482805)) (lf 15772475619) (lf 3391835) (lf 837769598329110580))) (node (node (node (lf 385041) (lf 8265096220299510841420) (lf 385041) (lf 385041)) (lf 1044953874094915720) (lf 62129856929895) (lf 98967589650476)) (node (node (lf 50031738724379) (lf 720650712136286216) (lf 50031738724379) (lf 50031738724379)) (lf 122610110881991) (lf 8121032793) (lf 131955757547606)) (node (node (lf 319497) (lf 738671705165348884) (lf 319497) (lf 319497)) (lf 6241820701) (lf 3293473) (lf 8264952078723155656732)) (node (node (lf 991285) (lf 882793492861452320) (lf 991285) (lf 991285)) (lf 108203214782563847118798886) (lf 3539301) (lf 8043699249423435006004))) (node (node (node (lf 29139004497941) (lf 8265123246295321624660) (lf 29139004497941) (lf 29139004497941)) (lf 100344827939107644646129676) (lf 132507192107185) (lf 116560312827956)) (node (node (lf 85837127663781805736280076) (lf 675621309442588684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 48934106603545) (lf 16376496348) (lf 136354743648356)) (node (node (lf 33538393350187) (lf 738671707715567636) (lf 33538393350187) (lf 33538393350187)) (lf 53332690034719) (lf 3359035) (lf 9150503880653881835548)) (node (node (lf 4094124077) (lf 91264431505446) (lf 4094124077) (lf 4094124077)) (lf 8121032807) (lf 3424627) (lf 9150611980239078457396))) (node (node (node (lf 1237015) (lf 9150639026026098540640) (lf 1237015) (lf 1237015)) (lf 12396644407632502292496) (lf 679987) (lf 15436529766)) (node (node (lf 1318945) (lf 82468338319372) (lf 1318945) (lf 1318945)) (lf 14564384921) (lf 3178765) (lf 8486313005409049673752)) (node (node (lf 3154468903) (lf 891795194558070806) (lf 3154468903) (lf 3154468903)) (lf 123710025212065) (lf 3195211) (lf 9150666010240467468316)) (node (node (lf 5033730115) (lf 114354578604074) (lf 5033730115) (lf 5033730115)) (lf 59930564976683) (lf 3506557) (lf 1008922876978135124)))) (node (node (node (node (lf 188423) (lf 7896161328929044070458) (lf 188423) (lf 188423)) (lf 14564253893) (lf 7315497005) (lf 98966515908636)) (node (node (lf 88520954929301) (lf 114357061681226) (lf 88520954929301) (lf 88520954929301)) (lf 121510330785941) (lf 8121147479) (lf 1117004865827602439)) (node (node (lf 125906229502117) (lf 96761989693452) (lf 125906229502117) (lf 125906229502117)) (lf 14899970267) (lf 3162395) (lf 9150593950447406153752)) (node (node (lf 134152566751396) (lf 107757106135066) (lf 134152566751396) (lf 134152566751396)) (lf 107598678076773038304280612) (lf 3277151) (lf 1008906384169500724))) (node (node (node (lf 3288473613) (lf 8855419052257054507084) (lf 3288473613) (lf 3288473613)) (lf 58829979623499) (lf 132507192090855) (lf 116559775957036)) (node (node (lf 10404369013426501156891) (lf 792708304429465608) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 122609976631447) (lf 136905708437720) (lf 126458467762266)) (node (node (lf 860197) (lf 81368826724372) (lf 860197) (lf 860197)) (lf 14832853197) (lf 3195179) (lf 918834390011314204)) (node (node (lf 33539064422427) (lf 999887084515311648) (lf 33539064422427) (lf 33539064422427)) (lf 131407143526567) (lf 3359083) (lf 7896161325630509187124))) (node (node (node (lf 46731190509573) (lf 9150593983432754987092) (lf 46731190509573) (lf 46731190509573)) (lf 129757137707204) (lf 132506789224625) (lf 125356405981236)) (node (node (lf 10738704532) (lf 747678904554258444) (lf 10738704532) (lf 10738704532)) (lf 66526963769429) (lf 16510599358) (lf 131957099724906)) (node (node (lf 59926403964941) (lf 855765298027413524) (lf 59926403964941) (lf 59926403964941)) (lf 15101321431) (lf 3244351) (lf 8486457122796149047324)) (node (node (lf 4094009373) (lf 8560081975002093977638) (lf 4094009373) (lf 4094009373)) (lf 8121098345) (lf 3408249) (lf 954865387798429754))) (node (node (node (lf 10256777031044749778950) (lf 8855491123045232099428) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 16175079633) (lf 2023635) (lf 112162668904506)) (node (node (lf 10625473221738958618640) (lf 96760244682764) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16711885013) (lf 3293453) (lf 963870386016665624)) (node (node (lf 1450033) (lf 747685501624123418) (lf 1450033) (lf 1450033)) (lf 1013431976714764448) (lf 3244369) (lf 8043591158634331406380)) (node (node (lf 46734412128323) (lf 1071984262045827114) (lf 46734412128323) (lf 46734412128323)) (lf 109412288176133265261412394) (lf 16643981319) (lf 1008923976489762902)))) (node (node (node (node (lf 9739988966106397196292) (lf 9150566947541339553850) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15637995657) (lf 15906726061) (lf 116558702215196)) (node (node (lf 119307817394327) (lf 5534689829625983565832) (lf 119307817394327) (lf 119307817394327)) (lf 9002984002601856041108) (lf 16712130743) (lf 123159530176596)) (node (node (lf 125356406571173) (lf 108856617779212) (lf 125356406571173) (lf 125356406571173)) (lf 6510321755) (lf 3293467) (lf 9150666008041444212760)) (node (node (lf 105015642841255) (lf 122052099522586) (lf 105015642841255) (lf 105015642841255)) (lf 9003074085041039229092) (lf 3473761) (lf 7527109350565335220276))) (node (node (node (lf 5436088337) (lf 8855464088253328293964) (lf 5436088337) (lf 5436088337)) (lf 12175328519692063694914) (lf 131957436268774) (lf 125355869110316)) (node (node (lf 33537319477275) (lf 7969786148149640167432) (lf 33537319477275) (lf 33537319477275)) (lf 8191327264458147414166) (lf 1007675) (lf 125359358771296)) (node (node (lf 32438613270563) (lf 720657307058569236) (lf 32438613270563) (lf 32438613270563)) (lf 15101304989) (lf 3440941) (lf 1008906382558887964)) (node (node (lf 94905178124558541550665754) (lf 747687703063347236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076843046387410583718) (lf 3506539) (lf 8265105214304626065460))) (node (node (node (lf 99516339658901) (lf 8855419057754612645974) (lf 99516339658901) (lf 99516339658901)) (lf 7449747535) (lf 1007735) (lf 136351522422836)) (node (node (lf 2214846491) (lf 882786895388639244) (lf 2214846491) (lf 2214846491)) (lf 123709622509781) (lf 3260675) (lf 8264843990133075312664)) (node (node (lf 90673421238059478307602444) (lf 82466190868502) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 53332690018385) (lf 3547567) (lf 8855401011470265925660)) (node (node (lf 12819325111) (lf 999890383050194982) (lf 12819325111) (lf 12819325111)) (lf 15638257893) (lf 3506553) (lf 1026922981836488762))) (node (node (node (lf 14362787991) (lf 9150666050922397696102) (lf 14362787991) (lf 14362787991)) (lf 6107603027) (lf 1728691) (lf 125356808634426)) (node (node (lf 10805813401) (lf 738678302235164684) (lf 10805813401) (lf 10805813401)) (lf 16711884953) (lf 3244303) (lf 9150422813661565763608)) (node (node (lf 1466419) (lf 972865486348091418) (lf 1466419) (lf 1466419)) (lf 6913040483) (lf 3391829) (lf 9150395803058917769260)) (node (node (lf 14295867589) (lf 972874282441457712) (lf 14295867589) (lf 14295867589)) (lf 15839617250) (lf 12215058456) (lf 1026940574022533210))))))
set_option maxRecDepth 524288 in
private def p15574 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28044aa8223008627e452e801312d2087c52f89fb0a1e285e0f684dc806f04b401b48638a22297a2e0c0110492096c2e045e182a617822f9c181037917c6111821f123a29fc48f450b851a142a01bc989006e273a2f7c51309bd17b62a785d08bd7149c07b450b83da017428584de8bd3089c49345e584b626c22f1c4a309a500f613b845a806f00dc4d3803d144105ae2c6830a807b04ec4f0803d012608a44ee403d807a037c0b5890d017a03dc29484f114d60544001c0290006051227ac4f50a5a03da1a6c58d069a0c2a2f0c00f021200a45398144806f24340a880371442174c4a880c1001a00a4279851114ba00844b2808114bd176e251835709a5174e05180208b9f03040d545c98bce16841b345598ae6179a0edc1db029106ae021851c8347068c23c81aa83b714ec2ac81da89ef05c427b45c1806a29a2272c26109c914760b8851c875b006c1d6408381c2020a1fbc4bb07ed0fe625d83f887eb12ec1fa43f389760fca187c4bd061d0c2e25e830a873312141cc420d8036083203ac01700e901de00b807680e3005c03845bd84d6285a0c9c48903250a4e24382928523121c14841bd897e06f2188c4bd06210c3625e830c8b6f12f443141c3897e070a0e0c4bf038106fe25f81be851f121c1474395890a0e521cbc485072d0bb624582ec8b53176c2e7458b8bb6162a2d1c5db0b51157e2f485e48a13174c28444fb8bc213ea2a8c55f0aa115262af85488a87157c2a145258abe14922d0c5a30b4116562d185948b0b168c2c245738b4615ca291c5a30a4507ce2e481f28b6317242de45718b9215c22d5c5c90b5513862f984e08b3317cc2db457b8be616c22aec55d0af515362cc854c8b2f17042cb454b8b82152a296c5c10a5913762f184dc898f17c426345e78bde131a2f2c5e7098d17462f284c68b9717b426345618bd6131a238c5d108e113862e5847083e715840f9400989c2002226fc4df0011137626e8008950706e4073817103b5297e022801714bd29de25e8a7685c71274171439f891a0e7a0cdc49103350a76247829c873b12341ce43a3891a0e8a1d0c48d07410a8624782a0853f123c14f429b891e0a6a0ccc49103310676248819c896b122c25a44b9891612e253cc14b14eb063c08c4097812e01ea2a0c5c90a81155e28c80f689670e341ff42ed85da12ca298c5310ba6155c0ee44b3893a12ca29ec53d017a02ec471453d920a03044a144f78372052429e859909ee1474000802894db027403d451d81ce06e428e80b28a3314b429485c10bc614ec28c8a848a6f039c0dc8175021614da2aac0e7003229e229bc1490a6e178c2aa451d829229d428e4a21827222ca2adc5990ab522f6096812f1179145e2f085168107010404180708a030844161430994da0522182c309060a2882091c019024500c628080308aab15545414a8180322a02543c2fd06f5299e13e8a20805b299c0164a6381320082285c5c10a15139600a84e514c908fe0f8823e8adf178c2b740738062298c0394a85829200140594a6584b2005453245058a0a00c211fc3f1047d13ee27d80308b9b17a42e68470950706e40ed401f802a007a2acc5c10ab114ce018853301f92a0602280e5037202cc53c85110a3529fe0f6825b14b300240188a5909b929f62cc853c94f70ac403e45658ba615922b6c55d0ad9299e533803089fb13f401842c5806209bc16284fa94f301140384a77863e0a0c1a5830c94eb170429d4a738a7a166427b4a71898e175c2f485e689d313a42c2458f8bd2163a537c5110a7117662ed85d88a07140c018457f8bd215fa536c03114b214da29ac5e10a690eb608583ad024513b62e984ec8a9f17cc2a744f18bc613c2510c471098e28842e54a6b8bc614da534c0df017a00c40158a6789f6178427744e58ada00c4272850489ff13fc018420f8062083c27f85698ba615a2532c1f1041d14462e9851094c714442e984fe8a1b17842864a618b82147252fc0e500e1297604e802094b7178c28c4a598bc613f252bc0310a67295c29345078bc6141a271c4e30a6516e62f485b894af178427d45c7888e139e27385c694ab04b41d74a538876135225bc48f03fe0d0414d42e3891e0b8c25b44e989d2177a528c0ef03d5293e19580f506d1293603c81a8949702bc0664a4980be2906248818703310dae263836b1482179a523c49f147529161b4848704fa16742c0829094870d9c2bf8a418bd2166a517c48f050a0b941a180610539151e2638a2f0a8d28fe247818900c6066251ec49d05da28ee24584b68b9f173c23845218a4216062ed8580947315f42c6c5f30b1916262f985888ac7176c2a344db83fa00242b185e109b528de2588367146b17642ed859c946712341ce84cd0535065e24881968aa717842a945138b82144a1cdc40d090a0e6c518c4c70b5228be2ed85ea945b0cf412a4a2b88ea11ec1604a29812e01a22bac48b093212da162c5e10ae90afe1628477057d0dce1b984ce944f0dbc2674473885611cc512c345099d288e19184bd046e102418584c70b1a28862f985e4943f12f4204823707ed169e2f485a6943b056c26385410b9217b250dc4bd064608dc1884863863e0c3242ac47b08ee04941df484b90962154166886290970b4416b884a94330c7c25e834b05060c2a50bc40f0652092a258c4830961) (q (ReplayFast.packedGroup 6 0x14019890c800b00040408003116602544ee808912ca00dc53d89df00fa0acc4ed8265131203a41518015028e05c40028505000e15b4106400582e206e4184400392aa00060008003000a22ec0198912800b000c000800b122600e44f78131044e27ca001c0050002002c00188ab11f600e44cd8131044e2682001c001001600dc0078002802301ac1a180d8801f003c44e803503ca22ba007c1e5001e004401a81310bd1004609882271371003e0078035007e2482007c905007226ca001c0030016042c000802f09da003c4d6803f00b5003e085802f001d000e001800b0216000401785d309d9000e005810b000200bc00880030056010c28e891b006a26b2015c943006a238a001c00b0216000401780110142297401580030072016e502813100b5028646081ab1145016e1138a088007042c54080028057246c54088ee802314f428d801114ba2272008c10b123623bc0dc855514de0522000c0050002264400588bb026227cc111822713d627bc10f82291226004412489ed13e2016c015825b03da13cc27c85690aca157410681fd059609ba02dc0c1017a254c2e989a88053061c0cb400d89460d5c26b400180020016097800a800723bc2e7892a8003002c01b8001000622ac00289610262298c4d089370446089c4cb899b0452087c52e88fb002209244ce899912fa0324015828d03da13cc2b281fc800b00140b7801903ca25f409889a10446089c4cb899b043e08a447d82491332267412d83650589001607081e512f9000e0b7810b0032000c0f288af01be04c4465889d017a03dc294852714d613ec0a2814b02fa114c22b88cd04be2312001c10b003200140f2800300b6298c06b802901be250c021800d026200844dc80a10446087c4da89af0a1626c2014c16f0bc2042c01480a50bd614d40a2814b02fa18a408d8419096502960b7810b0032250c021800d026226e41118227043e26bc4d98a7f136100a60b78019134a253c098800d139613d4014814b02fa114c22b89cd139203dc12f8a5680b7298c29e400383ca00640b78003014a016c4b1813112e6088c113821f12da25c42e0896e80b7016c0b7801914be04c428989b90062089c10f85e5136502960b7810b003202f44b1804514be143c0988a6b13720514111821f004a26bc50b89b0800b05bc085801903ca001448280df14c6238c0218131124e088c113891d1242004c2f8405d8832011e21c83fc800b05bc00c800311de297c0988513124e00c4113821f1242096c48f400381be03944b14001801605bc0008995115600144be80e311f6000c4b080470192298c49b400391f600144be80e3111e22340b7810b0032029449b800d0192020c020850f0a2a144c26f84f10a0e29ac2718031000600ac02e812302aa055c19681f705020e2410581f30b950296002897d01c605bc00c8021014a267409889a1044e087c4cd899906ca096c299404781ee14bc00fc55b03b9001647d800514ba2582002c0eb000a174c49b400582de042c00c800d008201c428785150a26137427180310246082c4cc821f02622682000c00b02de042c00c80370212076c00f84eb01ce220c44288c1115e06e428e84f7000a14640a48001008e05540ab84ef01f214ec535802b0652298427e85d1069a02da073c01f09fe26b401080e714c6255c00684f5026200ac5048223044e280c1248a0481cf26b400f8509014a281c073850d0262149c50480f9044e0d945024509815208a40988a0889ff042c2e78a8109fe298c28444eb82de042c05e853d115e26b40dc81490a7214442aa8a6312c5076e0b7810b0a3613b428b85d314ba255c4b5800d03b613cc27581310052282c504814b08a605f228bc10b0b9e2a0452e85168a3705bc08580c109da14dc2e989568a2f174c49545098a36250a27fc51b12c50426005816f02160424276c00f11810426084800b0216246c28e8a81008623bc53188e289d705bc00c80e509fe04c412f8a09044e28120edc51114ba039a084c00b02de042c084801f09d623040dc81da89d705bc085891b0a7a06e40a485390a22155453188ee82132274005816f0216246c0dc81490a7214442aa88ef013a072430040e794be25aa00fc0e701be26b2007c1b901ce076a005c0371312003c459890d021214244d380df09d600cc00580f70a5613b400f4509806e079408444eb817a07944d341099312273c00788b3121a00cc005801f13b213ac2a98a8281670d042674005837205c428b8535016600140a440b38372039c059400f931200dc4868109134e003c01a80df017a008404c896500b703dc431852a801f00dc4e7890d131204244d380df017a003c4df895101ae010c4a8800d006a147c07b852b0a1229d402d451f871a18a2007c035001d146e0b881b90aad042648689cf0ba62544084814783ca2762084c0c1001a010c0b881b901ce173c05981090a36147c4df850914fa016c53c8146871b05841ff847d071a066408e400f801e054c27a802893570e3c1ff499385c20a1425b496986ca09ba2abc0df0aad245e0f6820c917b107c0b34037806e274c48b88bd12ab02040104917806e274c45e803713a627940b78019132625544d581311402089c4fe803f01be087c11489fb13fe096c1b284fb0a4e03e405e891692ab00dc4e989e50216264c00c81310ba6) (ReplayFast.packedGroup 6 0x100204cc2d7065602640928003039e120c25f83ad0ce2131c0a0854308ca0f5c1e786730cde10841c5839f073a0434100815d004e198a232c9d1025a04ac0ad40998006073c24184bf078a0eb433885d10abe05042cc85d709621184249846507ea026421681d909a913ee0e78483097e0eb42f344e38666138a13ac42304e913e6138825489ef104c204863f0006190a27ac331064a1a320dfc17b037d13ce253850089e30cec16f80e689df24f405e88d489db0f3c1ea86c889d7125433744df821e044432b427584ea09521ccc0af0296000c20c841d023605f426f839902221a42274c381072d138e1aa8316828f051c27180bd018224fa271c14711b202ec48044df815e009c1cc88f7029a23d2265c33f02060362225c40b082a112a259c2370615115616c845384fe0a421fbc29104fe19a2143c335050d0f8e1f183f70bfa016430243f780a2013c32743e38bf2185c029861e8023004406b439991e6260c0a88984850f0a1c18c438d8282263a023c04700fe01ec178867486f3172c2738444856712fc0e1888b0bd90056267801502cd06fe21281648137171c2e54047808e026c0df81d9056305f40f342318b560e520dfc04700fe128c0ec84d705620aec26a81e914da079c22a84530461051e47a8979019224c204fc5b107e9026e0a3809b013d06264ce897d06ca266a04fc66100fe027c0a380470c3207440ec831d090612fc25184d709aa0adc15d842d056606fc2e585ab09ce062421f84cd02ce04340b281770732049408e819908fa0efc1e284470d9a1b5c1c0841a8313051c02381d9031106fe0a3807f0946011c0ec84d509ae0adc0df82b3899a059c2658003022e10fc0c6838b090106fe1fc8189899a059c0b283990719011e04f80470c31026e266817b02c9026625f81cf0565011e0a3831d099a120c33084bf00f601fc0e8846707c6025c04c809b03d606fc023817b0cd202bc3388631075a06220dfc1eb02ee119c24183790cd2074418e8483097e02bc33983f700c60d0425484c70aa206fc0c0864886f3074418e84bf0bb60d5c19e842d06f209a433984a90b96139c22444a9880a103c206844b8d26000c34843e380fe19840a3831d08960f8c23381d1090612fc2638551037e02bc334418982820622233c28906b20c6a225c44b028d115e22b86d70822190a22bc40508161912225c4cd075a18c40b2816702f619cc1c684050ce1106e1ea839687f30fe420684070dad0fe636584050d990f8e0bf8181033219221a6c1af0c91051e03d814705de01fa0a3c07f020219a403f807b028e04141f1414780fe051c073809f0cc20d34536861907ef02bc1c488ad025e04944c5434d80fe051c073809f0cc218641c480af127625fc06488fc828f01fc080809f0cc201ec04b839903b20f8c3348147050a018c14d8483097e186432481d1064a02bc0c081bf0aa207fc10184c70cc6104c3364147828e012426783890806120c25f86190cca0744192834c87c70d5c1bb43ad881610541d686708733025c0f441478922123c036410185120c6204fc147090601ec04f807f145e198425f80ff0062040406b80d90092017c18e83390cca192433586630cd209fc0e682d7052216141cc85e70ce2104c1d6c0030cd90e6625f8409046e27c44ce81b70bcd0e4607f81e88713199416b866a82030cfc08080d8828f01ec04f807f028e19d21b1c4e905210d4607f80d6813f026c04f80d6869b09fc049c0930ac10c560a4828e8613120c25885d705e7169c2af8467072d0bc624e82f114750b160608906852b049c09284a9023605f408c842107b60e2c1ce81e5030e133c2408199034e0a5406a8a28854f118423582a68567102c0a085d10a9e06f200bc045002d0a061408a1306c626d2140c35f06ca26da137c40d04bd077e1c0839882e3091412188de80e716842f34041808201144684017802e01ca091c4a90901042e0b8810b0a62048a0e2c0d5099d062e0ef818b0389099626282cb1489097e1bf839684bb09f4165829084b7017c0cc420b87aa12c20fec063033107de19d84ce83e70cec14d41ed893e0f8c25a41dd85120c520edc521052106ae23d839c8313131c2a881c082df168c2dd41578842116a0aac5cb09ce112a0a4c5850bcd051e24e8a3a828b06240e541098afe169c1ca846b051d03ee20585d10b320fda07cc285053d03de10182a081d3172c2d883f881cf0a1414e40e385e60a6a070c491099d02de29185e6814b0bbc16040a18b360d9a04ac4ab00f20b9416040938b020a4201ac3210069016e10a829a808729c4258403787020fe201ac27f062100c61a280d8803b0cdc18c40158922123408e400f88aa10fa002c42b04ad000e20d84b28003000400189cf12aa04bc45d40038002001400e800f000a000c45780351139001600a812f000900be1c8848080330d0424784ce802b00140b7810b003200040408037001e000c45588af01be00540498087118e229c53d807d11920acc461826509fa140c53584e3028a0eb40a588cd08aa05f2015c343099d005606f816f0216006404088c50126021c46388a714f601f446482a304ba0d8c27e84fb006229ac293859702920d4405780fa801f0014000803712aa22ac0f2816f021613b2005c2e7000f0d5c1ba40058002000c45980050122269a002c0031166))) (q (q (ReplayFast.packedGroup 6 0x1e9a085c0eb021500ee01d84e487fb07441fe44558642115211fc261047d038e19d80e283bf101c0ef405b8946016a12ec32704b912de19c81dc87630ec409344b5882e13da0c2c4bf0309124e135836689170414543447185c20a6a229c42d0487078c121444b83b2090a218c2ef057d10761e48111082a097a1cac40d07290af6251828906b20af21ffc3ff083a103c206883c883b0ffc43b841310850ffe2028409080e20fa1f3c1d503ae1dfa162c3e7058a25fa14ec33b05390ff61928a4a85a70b3c16982d510ad0fb6209839487d30c8413f828e80e701cc1b643e7819202ec47e43c1866e09521dec32108a50eb61c08407072d0e661c5839e86eb11ec23a82c2860b0f0423a83bc85ef0d0407340e581ca25ec060890281cb032405d88f8802f039400b42f1866e0382048c4990969023e13e828e810f021c44f4085914a021445040898122023c044892885c7127c25a42b394860a3a137c38b077d098e1c784008487129426a423b83c6003202dc35705be0dd4142805b057908d62d88592845f10ec0ddc4a109a5067624a84b082db084c11740c787020e5205ac4a503c6135a038c38b02d9011619485590b790096024819c8003002411a8001008a06fc33780710cda103405a8025018e10fa05ac37f081a09bc1ca810d0226059c324842b032e198c23c81f914760bdc33240258002011c2d685850b4212642698a3b004a0d2416482f70bfe0bec332866b0486293c30c4071801219bc05a848b0cc212fc0018429038619c40b284cf0c9210140bb831d0912073404d4045837e19ca000c009037e00041f581c3069a19d2000c009037e19cc33a866f09d608d40928661001206fc022800100e210fc00180c7081a19b2038c0b5134627dc1a681bb038601c433640c7816a000c20f866d02ca059c0bb810d088e09bc2d185c4816b10b4217823b0ce101c603881d1039a186432481b300be17fa038c37f081a120c25f830500e219a2000c00107da10bc21f8a1480e3120c25f807108e216ac095839680e30a1c332827d08ce199a022c125046a120c33084bf0012011c4e8898d13c2259c487834d036606ec0728045036e01c40e1850f0cda296c206837f060a19a405a828708ce031c3328a670ccd017e02f83508477107c1fe4235801206fc1e28235047612d413183d704eb0f3436a42638da60f3c36d423b846a00240df823b0da60f3c24c86da84770f5c11a83cd09321b5211ac009037e08d424d867307ae19d211ac009037e19cc1eb83c5096a19d20f7c49b07c212d20e1c429022e059a0c2c4bb00ba1a0a004c0090cc1060e1388a2c82db0f7c1ce41498942294a09fc05d0db1026619c80d880af10fc269404d86720c5a012c2ff1475008e24d84b4802709ac2e44009804612fc33a8631039e0eb4012866b00ae19a41438665090e0c9c2f3858508ce199c004825d0692012418b831b067211fc30c819900b21922004c4bf075a073c19384870bce16142fa82cb04fa03b4077828f0522004c02480d70c3203d402c804d019202ec0a388fb036a04fc0f7854d0011015e3358631075a073c25f831f00ae186404c834305c6036406d866701de03fc032834b0bfe1924169848901db01cc1b4409980ae1864335831f0c620eb40e784bf0cca121c51e86670132036c02480cf8292097204cc66b0cce0d2c181835b0cca09fc24384cd068a198c04c847507fe288c33840998c6212d41f383e902fa046c3368673022205e44e240838292115202bc66b017202bc02b82e305e219942ff810700d203d4028892c80af19ac18f83030c620eb40e784bf06b6199c53b834b0b2a22442f34025804619d424c82fb1475008e02386310132112c30c866b02da008c27186688047199419783ad0bea073c24184bf015e09fc26385d10a4a16342cc8035061a008c3318027046a23d447680d1019e04fc02b804d0bde020a011c263015e199419783ad0bea073c0e0833d0ce610743388141047623d44af82b300460094076846d030a060c1fa84dd086213f20e0c33d04e905b61438669015e0c9419d848f075a17d40e78483097e131c29285430aa2124c32484cf096e0e64338814111ea070c4c8895f0382056c0118025030a060c11c823b02da03ac52c44b7815e0c940e7810d032e06740bf80490566054c068449389060eb40e784bf098e15240c081b1056617fc0a082f5020a19c40548003009219b408a8192883b107427c4465869210b426c444b899619aa1aec585051d0266318809906b90fde07f80d886bb011c1ae4389882e112a1aec35d039e120c25f83ad0c3211941c48665064e179c2c285a1048617fc07f80d901ae0ce402483f684870c9c12180ef01b2035c19c849284870c9c1b68369069212dc1a283390cc619a413f8455051e0924121808511dd12de19380db062e124e02484550cd111961a180d901b603fc03280cd8bfe06c432440998c62073c24184bf008e0cac04c83ad0cca131c2e882870a4a163433480af14ee199c142846509260cac05c835d0bfe041c07a80cd010a2572249c28505ca23f401384b70cc5119619582c905ba17fc25b8663004e0344067804901de02a2105c2f905390266318832b05ae13ec2c28099069a082c23182910092046c0ce420b85ae12fc19581cf09060eb4336855f0bae082a0aec38f087a) (ReplayFast.packedGroup 6 0x197c0878131137505261e282e304e9048e2d78039078a0524091817d03860b8c32f84fb0d3214d40abc1ad0c25048e01c85af078a05240bb8003091a10841ed850f03ea04340df811905c6062c0c386d90c8e1a1c0cc840b02b6012429f84cf0246160418e829704f60a4c35441498292055c28781bf000604640f681450db21a1c3238141027622da0abc1490006062c18285310db21b6c343864702f2050445b414980060f140a484fb0db21a640c781570db6062c34381b5060a191a0dac179028224444f28247048a278c11089e682af0f6c1108156831f0f140a484fb0d32008404083a5072614d4220850f07b216d42a581bf0232063c0da453580061b6420484bb02fa1b6c0e18429016a062c0f180150cbe0d2434381e9063a12240e680ef020a14d436345af80720f143e881250b5d0eae45c83ab116120be0be842100020e7e0a281cb023211f41cf47d18aa2000213ac2750db51be60a2800881cb039437c47cf83c200022d7c4a104dd0c162148164807300e429886cf07921b541e28125060a083e1e9843b0db5052624f85af0041024616c86a880730f1404886cf03c60f241e986d502921b6a00dc01b0072083a3e3c6cf07a61b6a3d3c6450dae0504342418389c61af411b81830d311e961e486ce8f37109c1ce47678eb60c9c3b3479983c607a227cc40d09f11e5e0df80088f1706bc3cb47898f8e04443bc47858226043c3c4477f840e08ca27ec30f046e287c23584fc861f102411b8323061d00ae247802a8ef704441d643c383c606920adc1cf02b5042608484dc833f12041e1819f02490e6621e8242822f10a408b83988ec310a41cf47558ef61e940a087d089570a14161c4ab00f20b0a3a6c497069628da259c4cd02c90256142809482d70c8413f838103f20fb411b816a87f70a0c259438f871e0fea3a5c427074504de3a5813b026e04c44de474b8e9604ac09a89d68e97271c09689c08e230d0415046f98df22382383c8e7127602f44a346f9928202f449a43cd879a1b261e783d507ae21ca1e6c6c910f60f3443a46c987920f4c43f466f8d9e191c08a865e810f02340778089010d19b612180088cd7047408c8429073917d62538211078517ce03c80ac84b712940c3825b1482078c0fe81a7145207a22f8c3d1081a0c26242830908c2117c28445ef80c60be414f45ad83a2157a04fc485013d01ce25f80f503a201ca2b2c87908262112106c26103e2083229ac26b06d5124e194849284170d0c10544e182fe13821b1c3630961127617f8a4688330eec09342e9893a0ba21fdc41907f514ae20385648a07101c2d643338a5614d2063c407018d077619981dc84a71224281405b8676016a07dc4bb01f5094612984cd04a10bce24282f289730c8c2b042e985d212e22f2c3cb0bc91486192827f00a20a4429083fc86ef0bd41bb4529836606bc374443786420cb434643b9864214a21a9c3b90901056e0a0815a83bb0d4c0ee43fb886e0fea2f6c5ed10ae0ca441945ed864e0cb441d43e588420f920bdc141143905a60bd81688bd707342f941a980fa06a22e3c1270b8d17a603c81a28bcb103c021449b84fe0c8424d407b80f60b0a2b2c38107e5150e03580da893715942e8415f8a86057a17dc49b05f60f8425c45e184e22a1a11ac2351435176e0d7879884170184105430f87e608d4187454d89760c8c2a645cf83661be22e4c18b0f2d15761a4855c8b8f12ac52645c58b1a15622e0c2db059a1c42274c5a70afe13a42e0829082d705ac2d24023878a008a2e0c049021a066a2dec26b00e516de08681968b5f0bfc25c45ad87020fd22a1c5430b5d027e2e58381013d165e0ff8548806b00d428ec23507e513fe14984ff018d146e28d851c8adb07e429940a1863e028418545658b1a0c322aec42d09a5156e1c583a08a1f1084287455984fe16da25bc27f1435048e246838b02450d661ac84b68aaf219c13f88568aab29dc1a580a08aa7125c3ca455183c207220e3c1e108fe071a2a6c5d10b1a286a009c329002511c614284708a930d0c03082f9054113ee21384fa8a5312f4294453b8a760c8c18f883a8a77219c19488388a73158c23681928167123c21180b28087120c02143db88420e2c1ed839c8a6f14dc3d883310e5d14de194832b0e5114d629a831f064a1d5229ac84f06561d4a275c32109d514ce063835d86ba16b2298c3c5012114ae197852a89d707e4275452f882607e418a452b86420c9c3b0452984fe0c52293c1f90211148e16b80928a3f12543cd4315890e0c52160c4ab00f20b021bbc10506ed142e16682d710c111be24381150a16064c23784af0521146e203851a8a3b147420a84130f0914763c584171079146e20584090f05146601385e70ae6093a1f2c3e5073d145e28b85190e960ca43aa451986560cc44174517865a0c9c197874c8a23102420388408a1f0e2c1ed839e8a1b0164049450b89760e04203850994620e5a283c4a30901141651a84b08a07120c24287ce8143163c0504037880e00da218c079086113fe2c285ac89fb08d4188419d8796067227dc20100e113e61e8844689ef161414944eb84fe00d451c828e855301fc056406f80de0aa2272c73303a21ea226ec5d7096103a624280e88933126426b44d985a21c1a074c4bb080e0e04074422b842608aa26ac4bf0976)) (q (ReplayFast.packedGroup 6 0xc7c25e86cf082a179a019c00d038606fc3e3402f801a197c006800502ad005e006808f001a001430980070d8e03d405c8107002e00e411b8699005e25e41f88981004222a420c813312ed00be30986c701ea02e4083801706060c1c0578687028a197c033804f12920d6c15782f70122251a00bc0b912fa02bc29e8687028a019a002c007001a1b1c00b82870d7a12f418f80050d3200bc1a1862d007a1b64204823700661ac41ad834b14322264492899f0b2a03142f340338072003401e86d90066001c0028279002e0a1c35e8699005e0d0c31682110daa0e1c02283490aa21a1c057830f085a06fc3364045801a00e410886d5007a1b640198215002e0a142f782f9005e133424783c5012a01140e5847d073a1e92022c18d008e28ac2834033802e0be4006802f068618b426680050d32001c36382870d7a0c7c25e83c5081208dc019804d03ea080c36784850702015c1f9842d08b21b6c1358045133603144904057881216ec2df85a30ae6077c127810d004e059c323404d850e1af436380f90d620d6c1a58a0d142209244924033802e0be4006802f068618b414386bd000e1b1c1e282990466028c0c480af02921a1a017c3c50072001c0068017000a00bc34c82870d7a1b1c17c803306920d2c35884a3050a039c04a803d014a025c36c8237050226cc1b08a0e8067003400b8033078a00e40038005005e1a6414386bd097a1b1c02b86db03da013411b808f807a1b6202bc13f011e1b1c14386bd063e015a047c2f9090a1224367865f00c603da02bc2870d7a08dc20482f9006612f42e885e7144616642b9827b08d6082c14d83f30c5a07d4216824f08b2009c2128646809b0a1c1358a11112e0d6c02281f508e100ce019865f028a018c34380db03a218b2019c1d507ee18b2017c699050e1af43638279042a086c10e84710a920a8414d816d0d6218b4031827b071e0f6c1a5865f04a61b640ea8a22800b001c00b8287000a264c1ad4005802e00bc1348341000e003436382870d7a0c7c25e8039042a086c01985970542095c00281310d6218b403184030696047c33783e704a60dac48480bd130d00be0ff8250802f00340038039078a1aa401e8017005e013435e8337062d013600686a9009a015c00680390216084436783c90da9015e026800d0072084c085822f0f8d0136006803d0db212ec00386c7064e121c01c826904e6086c01986db0d6207b4165834b0aaa0d9c4fa859b0292157c0db86868067128c01e8039042209cc02b402f8db21b1c1938699081200bc216803304261b5421f82ef08ce0e1c35e827f046e053c1f985bb0b7e16042b9808f049601340fa81f9089a1b3c1ce847b058219d2047c32706be248c124828e809b0c9c1258a0f03ea0d8414682331366174c4ac40338d32102425d86c7064e08bc36d827904d600cc35e84670636013418b86b104f611fc31684cd0596072c34381d1062a07d40fc80710d9d00be0dd802e806708dc508821106961ac2017c5e30425005e006803d0db212ec00386c70d520c9c243808100720f141a4808f04261b5415c82b508ce0aec1c386bd04fe060c1048699046e10240a7830b074e0ea42178433086a16442c986db0b5215c40bf801709921084017401784260a8c22c8269043a093409389891166259401980168413001c00686c70d520c9c04780390426119c35e827f03060f1413a8273084611620c1c00d0072084c23386bd007a1b6436a8387069210b421f814f0d3209cc08587a4829f08dc204851d0615042e1008250811f0d24006803d0db21aa400386c700720f140858183085a10ec36d81ed09760c9c2438209042213ec3588699059609ac1b3859b0b3a167c2bf85b90abe162c273808f054e11240fa83f5029e01c4214864683070d2425d86c7064e121c0c186db03da084427d86b10d320b2c13583670b3615fc2af808f03ea052403886870852073c323418387b6108410a845882170034367810b048619d20a4c18b0ce9042e006820e807b00340a44023864e095412b826903ea0aca006c039078a008c17682128017054c0a8894c800f00e41e2800705d20bec1094007800e0e9401c82090cea062c26586870c5a060c32381dd0db2090c27180b503c6003401e842d07761af427a83490d621a6400580af07f60a0c4c8899513120c3c2c8810b08c2162c15541dd883e26aa0c1c675000e07740ec84cb0c5a062c343824309c602d4006842d087a1af41a486b10db202bc19282830282264418684fd0306164c34c84270b62140c36741dd899618b433a818b0d0e001c12184e303c610f435e86d9015e0e3201ec039067a10ac0028215145900d62158a248017060c11b842b0d31001e13a800b0072084c36a83c50792001c36781bf105d002e01c821303ba1af436a83c504ea05241e481c104ee1b643678699070e102411b842108b2062c005805b085a1a1c19f86a9006a02bc316400784ee0b9c01e84cd000d07b620684050d9e000c36c416382c605920dac4ef125d030647f8975018224f20b1c429023a058a01cc13d0071063e141830c8293000c36783c907a61b541c786da8263109c1008256824719ec0a086b8821f050433d82370ced00e62d783c505c616bc091814902461b5401c80030db2049c2d7818b037e1a1c32381410756008412d86470232) (ReplayFast.packedGroup 6 0x12ec0ea84830bce15842c2856308ce006c356846f037e18e200dc27d059a0a42008c28701ae001424180e70022006c0228149019e0f4432b86250d96075402c832f0976179c2c284e308ce1afc12e86ac819f035c241865d0dae18ac0ea805909760cbc06740e7850e035c0028483000603e432e86d70c561a9c0ea84bb028e055c02c832f07de033e27184670d8a033c35740398aa2192a003c0070071036632287a702461a5205cc42701cd020e13f80510521011600286a707a21a8200dc15d00231b240024007800e001400d80d7008a03a400886b900060e3c35a83c70d6d0046002801b000e004406c833f01d206ac1a28145030a035c03280490412120c05c800303861a0c352860f0122190c0e78082817303ec05c801081d30044074810b0173052c05c410b81d203ee0df810a81d3006c003801101b20d1419f80d700ca05140228049041203a433c86010cf619f433b827f08aa08dc2be858d06160d2405a866081d3006c003801101b20d140e1833f01ae01940228049041203a431d86350bf618f431b823708aa09fc2be858d06160d2405a863081d3006c003801101b20d140e18091067e05140c280d700ca01140248209000a120c0e780fb01d2180c34480830d1d03ee0d9860681d3050411b8021027a22ea008c0070022006a052c0fb0009006e00380d5000a006c02280e90c2e051c0df862f014a192c0a0865b01f7000c1c78657078e1962074c00700360114072ca41006502e6019808d823600a200dc0070412006c04680e5012e05140df810b0172188430d86250c3a18a40a081cf046e03a205cc145021602e400686b50cfe03ec365410b800a0f5431f40fb8282048a04bc38f012d0396046801b01aa001c00280670cae03941e3838f0cb1023600d80d5000e000c046806701c9023604684210006006c0038209000a120c0a281c3021e042c30d861d0c5218540a08237039e03ec21682430065042e0a28007026618d432185fb0c6608dc057897d01ea042c31e4133828a001c099816d004e060c3008683046e241407a810b0cf9060e00380af028223c430780f5021606aa0b6c67702821a4a099c145024619dc30180af12f203d4085868e8247009c48988f5046e02bc341410f828a181c310868d0c76009c091890101ea1acc085c33b01c10236001801b01aa001c03480e5028a070c04686210c76048c0a3408d800e035400d806901ca051408585f90c3618743148615046e05044a9808d1351042e0a28007028e055c0c4810b0d4a1a4c341864300a2009c05788d08217051408782370c69039632986170c9a196c11b81568037035400d800d0cae02f6139810a8037108c002827304aa09441a081f500d2080400d8133030600141e3818d071e05b42038145030a001c1048483041e172c2d581df021a066c0c38032803709cc1288201000a006c02bc3d50d69006e1288201084609541a08069078a11640fa8145030a070412080070412110400284ad00ae082c0a38157042e0c0407282a304c207c410685670ad215bc2bb823d07de083c00d86090d3e09b402880bc8037001c00284830abe0ee42cd86050cf21a8452780f500e602bc0a183c7069e006c478420f828a075c0e8802f0c65015e21d805684170b143834209863a08240e480d90c42081419180b30c390826143804501ae0816102832f06620cac34481c10d3d081630f832d064e18740e0862283930cac19284f503821aca0d5c0050d86000c1c786bf078e1b020c4c0050c0e180c11b860f000606220abc53d02ae25f406488fa831b183416d86a28313182c1c783c70c1902f64a28939017a23920c1c5f905b6187a0b6c6a505b6183a0abc53d126d053e0e9861481c7080c0d580e28293100c4d583f8827f12bc00241338c160b6c35041038406039c13c80710455039e1a0820504ad00f600286bb07a21ad2003c03d000e039c00280f90362184207cc3d70009039e00283d70cb902960528004812b12f425f867a800f00f400380ef000a120c04a8107037e039c07c80f70aa2061400480d50caa17f4317864b05ba073c0768101869202d207cc3450166150a07bc0f70d1e0c7c34640f786460ca435940e7812a041c0df803d080602441a2854303fe095a06ac1af000903160e681d30c6502e600283d50d2102960c580cc812b00f404a800507aa028e32b81b10c15025e2768004812b0f142468421037e025c04a8008812f07240f2837308b50256210848d144e02d2048c389096a18d2047c4370d3a0c8c344403d806600a4017811b0066290401e80390842038202bc0050c4e0f1c312403d81aa041c19d8068807300141eb81b30c2100be0178004806705140028009005f06fc0e18017801a0f5c366400d87aa0012003c00709c6041a003c3c5000a12b40818339063211fc23b810100fa0a1c18081cb0a86013400481bf08e6070c01082790efd001601c8007001a1b1c00280170d7a0a1c017803d020e0ce408083190a8601f423b847f028a00cc004804d83c6069a01ec613050e1aa416c804501ae00f407a862c808b0a1c04c8068807b035c4a380510c5900be1438301055a0abc18d4017801a005c31680050c26001c36381490d0e00bc01986470012073c52080290092019408686a9090e11542c185850a8200f400186d9081604ec0ad403d8c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x29942b3856f006623a41d88125008210040c588eb02e60fc411f88d1007602c4341403d807a014e46b803f803e00fa01ec3a5024d00ce01e801f803e00cc469400f801e236c4748227005d003e474800f0766235c113803e801f23a411288e908a215d4007800300a501c61db835280a70fac1e688e8807b04f444d401f803e0014474401f843e238401e805311d6237411488e70082235c0ba807514da233c075801f00e101d652e81a280a7079402988da80e30a940458076803f007c28a4033800a238c474822700662392032c12f11ad00fe097889a806701940108081044605c4019803f04b20d944b485790a5a03f2032c0df11a1014e029812d11ad014e01e88eb00830ecc093403d807a10b402988cf00420204133822311be245c2b58513008201d2029c24314d900f61518053007a233a029c2a5006500f604e807c806708a4473402f8272226a011c4bb097a12fc40e40158e3a21bc16c885a802304740b3400d8dc21d5c0298730800f02240438084800b00bc00a80110842000c0068007000a120c1e281bf073e002401980e51492018c011803d0c86190430a86330c6e01c4057827f00af10242a6403d802a06fc1e2801108420e7c0048007006629240728063040a008c017800d097a00142418057081600f434080990c360f6c33b81f5046e146202bc015037e0f140088421073e00240038033149203940318205004601240178003001a12f4002848301d21b4405e827f07b602442f381f509ed00f60028015037e0f140088421073e00240038033149203940318205004600a4086800d097a120c205813b02f500ce00a81bf002200bc00281190a1e06bc32c402f879e0012008c00507aa004200bc0650065004600880d50cad005600b800d097a001c0028483000600bc00a8457007a090419180f90d4e191413f855101b21a1431581cf06a2132c02485230d890116062864b039e18ba01ec003007a1a4c27d8056807b011434a84fb00790116001801508ae00bc0068005078a0f2c03f808d008a023c04c81cb08fa025a04cc4fb0d01023e1e28005011e043400684bd0906073c0a085d10b9616642a0815b08860fd41be809784021e6a047c2010e950236181831d0262023a03fc00507961904038c4fb0c69015e00286d707961b42022c00507ae1a5200ac429005e00341818007078a00f402284fb00290116038838b042e0bf4177805706b602d40924015885201c41c581c3091a0c0c02280b503c600540f4839106de0d1a022c12500ae0864108807f0089015e25083be808b02ac05681c500d900f600283d7079e1b4a017c007078a00bc01e842901c60be41018103008a01c423e81cb0b8e000201ec0f90172000c00680070406152431580d9031619ca017c02f000d00ce1a180da805f018c0724023828a083c30d81cf0c290046019802f01190036006800704b600ca006c00d0022008c0368099012d008e002828700ae0a1c00680490ca6001c0308621004602cc34681c903aa001424180030d7212ec20480a5021a151c0ea803d0cd1029621083c504060e8a01ec1930302062c33d402383aa0a1c003800509060f1401e86bb000602e41e584a90d7213d435b84bb0ac20be4101838b0ac628cc2ad847f021a072c0c981810cf5004600680050022008c036828701ad008e07f80068023001c07f800d009201b414380b30ca606fc31084f503aa1a3407780050c76024401380d30a4a19a4241818b030a131a006c011001a052c0df810f014a119c01140a5814a07540a740a58c2e075c3174023800a03bc14380230246052c0df810f040a04040b680910906039c32780a50cb6194432684bb04fa055c18a834903f20c6c32b84770215039e14382050306039c0a38157069202d433240e789060164073868b04ba198c2c2818b030a179a0c1c287028e055c1a480b50c31039e02c818304ba0a4431c8469016e039a0c1c5870b0a15fc29285e70b36034c444824506d905b632a869f0d561a3c311863d04fa01640ed80e682af120c0768329064e1a220a5c023000e001400b800301f2197408286950dae102425d82870d4e0cb407784830d8a0b5c0a586af04fa03fc31581d50a19052e34a86d7081212ec14386a7065a0a241ac831b0c560d240ea80ec827f0ca42de410b800603bc2a8810b09ae0d240768133897e12ec341410b891a07940f18009085212cc267410182020b3416b86aa82031a6c168869e808b19ac1d04017802e0012011c287000a007419b827b05120c5c1a4810102160f0412b82710402011409980230d8a0f4435f413390960f44285410b82020074215847f039600240f182b08203108c13983c0801b042c080800d017a1ad2080c00702020d443104101821606fc27a865303aa004408580ef000a0244099813f0202051e2a8818482031acc24180ed020219a2099c01102470414003410f86a2001a085c0d7000903ee135836c81cf074c013805901a5035e1eb86ba8023004404bc0d50ca500e61ad80b48023035c00880970006035430b865b028e06fc31781410071033e08c850e812f035c002809707aa189204bc287000a025c067805901cd033e0678004812f001404b80cf87aa195a04bc011019e003404b86ca81d31a941c786a2819f055c0a380d7050e081400283ef019e039e1ea86a0819f) (ReplayFast.packedGroup 6 0x5360f987de81e317c402bc005029900660ee801902b2018c02b815b000a05cc2e781e503a203c439e41738396008c002820080af0a1c330861903a212440fb841f0196120c33886690cc6186402b8666829b05340b98042805b1a5c01688388407040c100c0430366125c37b41ff800a120c3ac87690ebe02ac3b6409b8906026a0fec1710e061c3405f871883f7001440387f3100a02e43f241cb8366072c2e741f584fe09f43ae41f383a21d020f8c1f1097e010c0f981d10e6d07ce25f80bf0086074439c41f1882610343f340f18e8a1cec078873683cb1f6c3f087d90faa03c613580f083bf06cc37d40a9820a02a20edc4bd097e1e0200dc85f10a2006c3b141d990ae07e441d419f833e18b435486870d7a007c36341a7894a01f40d341d790b20b6443640d390da21bc42b855701a5073e21684f883970b4437b41c9817e204a0cfc19f10a60c943ad41c7864e1b720e2c4850a1106f625e84bf103d040608086a90d8e0b2c35841b58afe06d414886a481cf039c38f41b983721044207840d0f0506e60dc878d082e20fa0dcc413082a1e1a0b6c76f10ba21ac416871f012621c209cc4a702da0b1a097c145000104b609c812d025e22fa09cc8b502722752064c0c9075906d62d3857f075a0a44350419f865e0c843b2416d89a2067a0b4c211094e05b40b4419b906a0b34418418583360cc40c2407780ee010a0d5c49705a2010a0d0c7d70fba1f7c05c87d480eb0f7c03a40f7850e03da0cdc72906461cb20bdc17b0f6e0b443dc417f870212ec2d385cd075a05fc2db40a985fa02a20c9c32b065e1c220c6c6e905ae1bb20c4c6f301730b5c05c40f185a203c20a9c1cf02a501360c3804c8083120c0204073865601ca042c415010901de22e807680ff12ec03f40d3865a034a072c0e5081a10144034185864a1eba055c38104fa1384055418383060cbc190873c83071fb4192873880eb049403a407b850a0b84253821100f50066201801907fd02f608280bc82bf057c39081cf0e4d05be0c1816f0fdd060e16b82d10fd5060619a80d082f70b5c16687be82eb06bc3ce4173892e1fe20b8c4970ff505be16687f682db11fc03d415b82b60cac19887e282d706cc37a416980d206620afc1d703a21dc20adc73706521cfa03ac4a700e90566215801882af12fc25d8828815b0cbc056415383ae074c3934151892e12543e0406180c21cac19587b8829f0fa4147832d106d00f60d9803c815b075402c80ac829b12fc0a6405385ea041402940eb81d61ba416a87b681d70b3416d86ea80c30cbc075404f80c2013a09fc40f027d053625d882281f30b7c07c40cb867a032a0a1c5a50b32140a02bc0af0506015a079c26b06f103c618f874c81a3071c18940cb88560382061c3d1098a07e405f846108c60d741ca40b9865a07e405c846108c60d741f640bf814e1372048c34b01220ef4132857d017e1712048c0c301221562032c4a500c9022e2158166805b09fc1908051019607ec0578381077a14842c1857d0b0e03cc07885ab0b6216342a78525072e0c4418680d1022208e41a4802d0286022a087c23703f205ac2ae810e829710b450f40ef81de0daa0a3c1e30721022e250808b09a6076421681bd08da0fd209ec45f08d20d8a09dc4930aba0202098c4bd097102e620980b88247160c1bf82308157101c274406385f207f423e847908fe018c5208a3f053e011c09280010156088c10c83be80370cbc028801a821f031c064c16f0a5503063c28788817706d406080c9017623ca085c23709d50106242848710b100fe020803e803f074400f4109839a1c8a081c10302121bf416686f682130b3c16d87fc82071bd43f582d50fe9025e14180af012d024e07a82d90a41022625e84bf0f41007e13f80af097e007c0498361011103ee17780fa81b3084406c40fd844217ca07dc07900da02a207cc28503e503ae193872e81d310343da40e790e20b6442e40e59012101c40640e389ca07340ea8746814f104c05340838642020a043c4a7010d0136252804c81bf0c8c1fd40dd88560bc206cc2e50955035e212816881ab12542f240d3880e15b2065c40709fd03162038532817b0cf42f040b9865207e416b8108816f0ca407d40b389ce0202058c43b048501be13d806f007502062078080815b121c04940a7865a149a052c33b06ed027e1ee82e2813b06040e68192813315d453d8498812f08dc11a83f2812316542c785e70b36032c1b4406583c60192027c34301b90036006804f00a20164377404f8e16013c3dd408f897e16b2046c4390485022e25084d68113074405b83fc810f0bbc280408582be0e5a040c26b088901fe203809e80ef118c22f832f012501d6108826e80cb12440c3802903ce07a414a81a480a70cec1bd404185a6010416d82dd1091003e00789191216053448a404185a6219416982d9109900fe01f87170e1e0b2c389403f807e1704384403f85ae136201ec1af0de100ee23b847f034d00ce0ff8710805f1d9c197832b10ad007e25e84870935003e00789e902a6271a007c15902a2270a003c007003e00ba003c8db006623a4003803f11ae0ed4093400780a600cc01d800f11d6007c093812504c6062c46c88d111c60fc434181b911ba06840f280a7000e183a01dc8d9003e226c03288e1007a007c44d88e511c6)) (q (ReplayFast.packedGroup 6 0x12fc2e487a281231cac05c8728810f04541844071890604fc05b845f0a09016e0388086807f016c01f8069820a1e6202fc2f501fa03e201fc05b000a00a40128069007e078c05a823b048622f40f48371087e069c033807d08fe068c14e83b301220f8c4ad403f800a02d42a88355048610b40d7803f037202240c281b30de2017c371406980b600140148025037e062c05a823b06aa090c046842d014606bc0344091835e03aa047c6ef083a1b8a03dc41508261dca02dc4ad0002016c04180250bb60f440ba405b811e0244082807b06760bd4029805b0552088414d821d044e215203dc025095a01ec00085db035e1e4c3c88553017e0b343ca407b812204140f482eb011e08440f0835700f5024625680010199023e2568001019a04143e781e8810f1f3420787b2810715443cb4077898204f2009c40f002501d62eb85dd016601ca02bc0570f6901ce394808f0f3d01c620980e880d3146c32d838100d2044400480c902821e7c11b87a080d31dcc39087750eee025c3b84063897e03ca02fc1790135015e3e580b90f7901362548694801b0cbc0218077092a0032012c02503c601341ef838b0ec2143c158404d800600941218041087d011e0d7865a80830f9423e8475024e069201fc15f02a607540844037835e14da01ac52905b606bc0c6402d888e038a011c0230f8a04c43da402380461df420b87b4804b006c1a64023881e10443b940218692034200fc7af03621c0200dc4ad002d006630486050c0602e430540178002096c00b8001003600640c38491048602d402682b700e1006e0938019800212940c383c2802f000403e804c802b00a4000c145000100260a183ac8003000402f801500020d640118001002a0ce40048017007e0c040708319024a008423f812d02c2065a00ac00100be0004248802d0f2e00040118009003e02a40e18047002e128400c853b037a006c01286a9002a1a62012c0251016010401a83d3108d00d601a827f0a7607e411b83d301ce053c08585830b6200dc0db852e80830f4c440403587a621aa012c85907a6217200ac4a10082009400a810f01a6029c01a8880804b21ac38a886705b20092020c04109421c6c436886910f221ec0eb826b04fe08dc01a80a10b1e16e42af8349096e06dc0a581ba808f000400f8023001202a40e18017000a1fd43f480190a76200413f880b03f20054062828f024621f200ac03f0946043c00a4025814e00d200dc8151056006c01240358b36170c09d401f8922000400f802d806a002200fc00100be000402b8023002e173c00281df02d602e400f40238996000200fc1b30de50066288856480031e5c00c80231326000410884fb0106010401682ef057a011c37c809502921984092815d010e0dd4215827b08fe17d40b38165033210b408681770092067c19980630d8a1a9c315801f0d75018e002809b088e07442e186230c3e0b5c0da402d8032000410880830046264c248804700d2041c0cc81e908fe11f409c4023803201d4000821100c6020c061809108ce05b4011801b07a6024c3b5402380ea018c00c80010422020c061809101ba032c25181bd02ba203c10380ab005a1d943ad80230ed500b628b804103a2024c06f85610b46031c0398833005a1c12039c1f904d601cc38740df8126215c433871703b202bc02880691265024e436886910b2024c38d40dd8e92208440d8815104e1bfc07a82d9014e166c05b4091800a01d400080630032030c04840cb87fe07740dc40c38422020c1778279057a0d1c07080470df2081c279822d08fe065c0cc81610ba607aa048c06300320004108808300ea0242055c2c902d102460d985cf0df6062437a408386ae0b9c03dc047057d018e00c800100c601ea03ac01900ea000202bc1c3001100663cb8018804b206c40f810f104d008e087874e803720b41e98826803319d400c801b02de000400481170152008c06e83ff0036006428b8005004a05c40ab84b10086175c2ea81ff03a2015c41240258002002408b80a9004603741ff80050036006401281a103a21d0439c80c30e6d009628b800501e204340fd84bb0049015e0e4881880470004004811700360064054816f00460014199805702e2020c25885d70baa07fc0e887e08107015c0b88023000a0ccc072804280af008c002848300ae020c04881d102e61d0c39d8497096205fc2eb409186661f7426187d70fb61f6404887348107130c199848310061ffc3a087f101221fe202bc023000a0ccc02b85f1081a0434012c0250105015e0728056815300240ee80008037138c00c8183000200240ee80230032006c08180470cc202a430c81d10ce60a2c08281eb02ee0774065811707fe001424184a10922026c0aa85610ba210b413485a30b1a06ec2458349099a059c086819509020df420d819b0d961ad406f86ac8037000400481dd0046032c08b83ff000a006400d80470cc202a4024861903a2020e241856100861604231849705221faa00dc009019600040ee8023022e001400c8159015605c40fe84b10bae17542bf81ff0036020c0e8881881570014065814d015607440f884970e7505ce0fa875105061d4a055c023000a032c2418173092e12c42eb85d50ce202ac3eb4173902e030c408415980460ffc0028202822f0f7c08b4019801200040e182870031) (ReplayFast.packedGroup 5 0x2f4000402380f2090c0f185e9007610641614015890a005200fc41503a6021a008c4ad002e004200cc39303660062008c0110996007a008c023003e009400884cd0a8500960df802302c600f40bb8005004a10ac20f8047050e03dc22983810976103427c809b0b86169c2dc841b07e6064432682370ca50096015801e80230e4c0084023828e007e00f808b000100860d78060803f0e4c08e401b80c206c40c981c70dbd00562b085390389004e0d7817a801b12142af82f3011204540ed4001801a00940008029035e195a000c00d004a12b400085da801b1544009800d005206bc00a81d10c9500560098029035e185a009c01b001a06bc39281d10aa21e3a006c03f090600340098029000a00dc00f81af0366009c028855f0b86005401186e70f6a06ac3d68021061204d40e7824280430b5c06c87aa802b00fc0098029006e007c0d78027001a0144002805b0356005401080d90ca1008600281ab0172120c02b87b704d6084407d80210861005624181b3035e1bc4135801480b700fc0098029035e1952028c4bb0732196a013c0130162003200fc0130052009400f81af01ae01ea011c1af0f61004e2568001007e056c00684830f16004c209808302ea0f441358551002a12fc0d7878e80430d24077401586f20554216817703760d24528836a801b003400a81bf048622f421f401f835e016a00ac00d007e0094256815b002a00143c58013082606fc1f5817504d6007c44981290256225200fc48302aa05dc0948136802706bc3c8400d807e009425680150fa206bc121842d0aa2078c01b8005095a120c03d8021001a0b4416e802307d6004c00f84bf110e1dc439380270f3d007e168807b0906157c00f864c8047154412181e3087213542b085a3011e018c028400d80f6090c216855103c601c4046800d0046018c0a8804280e3196c26a807f008612543aa402180f6030401087c90ef21ec439785a5092a0dfc013857b14aa0212031c1270bd101463ba841d0f810086060825f035e1f2200fc5b30b8602043e987c3092a0dfc1d781210bd1004e29b86f10dce018c372400d80f614dc2418093001a007c05a824303160d242168021004603b400980f50dcd008e24184bf08be1ea403a84b08027120c0218013092a1f4a010c4830e661cc403a819c803f120c28f84b10086175c2ee85df0bb212f425f84e70b42008c3738729003e01cc0108a4e8047014401186f10dca020424981e108c9008e52780f5069202dc3d4818100450146399872d0e4e124c010c3350041003602b809100e21eac373805100ee0032038c0b900e203d437440938a6e1ec43e587c901aa))) (q (q (ReplayFast.packedGroup 4 0x17dc00286db081a0044316832b04860bcc00a81c5073610b42e18059009601541c183850102136a008c40d000a0d4407f804f009200c42f6801480131b643bd81410b4a00242a7842d089617aa007c187093e0b8c51e83e1024e06a2006ca4705fe002e0f781e3024e02640d1400784fa02b2000c3930022003408d8013001e00a426f806b0032132c00083e30382001c4a5817d00150066002800f001a00640088013082a0e4c26f806b006a062c019804500360c22007c0110726046c014800e802706cc2fd400f80260e4c008811b001a001425680270996019c00084f1038201f40be800f0486078c1f583b30345004e1c98011023600a414383930022046c0068005004e004c0c5841509be011401580670002007c184402b8022090c0f1802b03ce113c0be4033868a036a00fc2c90065004e00981b10c0e0c7c30440138caa0c7c329400d80220e4c08d801f0726004408d8005031600a40228037082a137c01d81470042003401182c9061100360088393023600a401b84150026003201dc28700720b940114037835e18ba012c1af0ca1007e2658024801b062c0228005001a1a6c35586510c720c9c00f400d8726047c000818b000a125c25885d70baa1624006801d066e0c5c1a481e300dd0036199800c804f06bc0d986e2804b) (ReplayFast.packedGroup 3 0x3c00386a880330a1c01c4015801600540df81190002078c020401580160004001843f0485003e0f686da8003000432b81af093a1b3a005c00b001e070c032400b801600540d981af0bf9005630981ad0cbd004e254804d08121b5a007c0010c16004c00781b30d9d004e000860b035a195a008c021005d0036177802280030004004c00d002d000600680010726197c08e81ad0226184c0c586870012132c082862d01760124036809d050e014c05285450d7a017c1a4858d015e0c940c786b080130034000865f03161a1c0898005002206fc323805d00110046000800d0cbe06b430986c703161a1c0e684bf0226)) (q (ReplayFast.packedGroup 2 0x6b400082ff0bfd001600086748007000409781ef002d0006004800b001a002c0008015000a01a40014005837e033a001c00b0002005404f818b000604cc00280190202090c0f180b5028e00e421683490022001c0128497096217742ea84e70b1201bc00e801303ce010c0bb802c800f040432f86b10c5a) (ReplayFast.packedGroup 0 0x3000219240d780050aea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15574 : (runProg 6 (evenMask 217) (s15574,get4 s15574 0) p15574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h64 h69 h84 h94 h96 h100 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5486 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u100 Z1750 100),(R Z7721 u101 101),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125),(R u69 Z3996 69)⟩,⟨⟨Z546,Z5869,Z546,Z546⟩,(R u57 Z2091 57),(R (R u121 Z2964 121) u125 125),(R u69 Z4404 69)⟩,⟨⟨Z797,(R (R Z6934 u70 70) u85 85),Z797,Z797⟩,Z2291,Z3386,Z4851⟩,⟨⟨(R u57 Z1242 57),(R Z7306 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2512 57),Z3710,Z5227⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z5570,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u100 Z1857 100),(R u126 Z2809 126),(R u69 Z4092 69)⟩,⟨⟨Z581,Z6733,Z581,Z581⟩,Z2188,(R u127 (R u121 Z3055 121) 127),(R u69 Z4568 69)⟩,⟨⟨Z917,(R (R Z7022 u70 70) u101 101),Z917,Z917⟩,(R u62 Z2354 62),Z3454,Z4921⟩,⟨⟨Z1384,(R (R Z7386 u77 77) u101 101),Z1384,Z1384⟩,Z2610,Z3762,Z5332⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5741,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1924,Z2878,(R u69 Z4236 69)⟩,⟨⟨Z657,(R Z6850 u101 101),Z657,Z657⟩,Z2238,(R u62 Z3182 62),(R u69 Z4656 69)⟩,⟨⟨Z1032,Z7075,Z1032,Z1032⟩,(R u126 Z2391 126),Z3531,(R Z4960 u27 27)⟩,⟨⟨Z1471,Z7499,Z1471,Z1471⟩,Z2664,Z3823,Z5385⟩⟩,⟨⟨⟨Z479,Z5796,Z479,Z479⟩,(R u7 Z1990 7),(R u57 Z2939 57),(R u69 (R Z4316 u27 27) 69)⟩,⟨⟨(R u7 Z710 7),(R Z6894 u70 70),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z2270 100),Z3325,Z4746⟩,⟨⟨Z1115,(R (R Z7182 u77 77) u101 101),Z1115,Z1115⟩,Z2461,Z3627,Z5029⟩,⟨⟨(R u127 (R u96 Z1583 96) 127),(R Z7621 u101 101),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R u100 Z2700 100),Z3866,(R Z5428 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5496 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1765,(R Z7785 u101 101),Z1765,Z1765⟩,(R u62 Z2780 62),(R u69 Z4024 69)⟩,⟨⟨(R u28 Z554 28),(R Z6147 u101 101),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u121 Z2121 121),(R u62 (R u57 Z2972 57) 62),(R u69 Z4516 69)⟩,⟨⟨(R u1 Z817 1),(R Z6956 u70 70),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2313,Z3415,Z4861⟩,⟨⟨(R u121 Z1268 121),(R (R Z7326 u77 77) u101 101),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2521 57),Z3716,Z5292⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5581,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u100 Z1864 100),(R u126 Z2816 126),(R u69 Z4108 69)⟩,⟨⟨(R Z595 u92 92),(R Z6764 u77 77),(R Z595 u92 92),(R Z595 u92 92)⟩,Z2212,(R u121 Z3059 121),(R u69 Z4584 69)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z7038,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u62 Z2362 62),Z3470,Z4941⟩,⟨⟨(R Z1391 u92 92),(R (R Z7428 u85 85) u101 101),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2620,Z3778,Z5337⟩⟩,⟨⟨⟨Z440,Z5754,Z440,Z440⟩,Z1937,(R Z2902 u64 64),(R u69 (R Z4256 u27 27) 69)⟩,⟨⟨Z663,(R Z6871 u101 101),Z663,Z663⟩,Z2242,(R u126 Z3204 126),(R u69 Z4676 69)⟩,⟨⟨(R Z1049 u5 5),Z7079,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2401,Z3570,Z4977⟩,⟨⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R Z7552 u101 101),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,(R u20 Z2670 20),Z3830,Z5398⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5826,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z2030,(R u57 Z2943 57),(R u69 (R Z4340 u27 27) 69)⟩,⟨⟨(R u7 Z720 7),(R Z6899 u70 70),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2274,Z3337,Z4789⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z7242 u101 101),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,(R Z2477 u64 64),Z3645,Z5044⟩,⟨⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z7641 u85 85),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,(R u100 Z2709 100),Z3875,(R Z5462 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5533,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u100 Z1799 100),(R Z7834 u101 101),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2787 62),(R u69 Z4040 69)⟩,⟨⟨(R u28 Z563 28),(R Z6281 u77 77),(R u28 Z563 28),(R u28 Z563 28)⟩,Z2159,(R u126 (R u121 Z2998 121) 126),(R u69 Z4532 69)⟩,⟨⟨(R u20 Z877 20),(R (R Z6971 u70 70) u85 85),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2320,Z3425,Z4869⟩,⟨⟨(R u28 Z1299 28),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2556 u81 81) u97 97),Z3737,(R Z5316 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5711,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u100 Z1869 100),Z2829,(R u69 (R Z4196 u27 27) 69)⟩,⟨⟨Z615,(R Z6806 u85 85),Z615,Z615⟩,Z2222,(R Z3092 u64 64),(R u69 Z4616 69)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R (R Z7056 u77 77) u85 85),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R u62 Z2368 62),Z3501,Z4947⟩,⟨⟨(R u28 Z1410 28),(R Z7468 u101 101),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2643,Z3784,Z5366⟩⟩,⟨⟨⟨Z453,Z5765,Z453,Z453⟩,(R (R Z1972 u70 70) u101 101),Z2910,(R u69 Z4280 69)⟩,⟨⟨Z677,(R (R Z6885 u70 70) u77 77),Z677,Z677⟩,Z2248,(R u127 Z3257 127),(R u69 Z4696 69)⟩,⟨⟨Z1079,(R Z7101 u101 101),Z1079,Z1079⟩,Z2423,Z3596,Z5012⟩,⟨⟨(R u62 Z1510 62),(R Z7576 u85 85),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2677,Z3839,Z5408⟩⟩,⟨⟨⟨(R Z514 u27 27),Z5850,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u100 Z2067 100),(R u57 Z2948 57),(R u69 (R Z4356 u27 27) 69)⟩,⟨⟨Z759,(R (R Z6917 u70 70) u77 77),Z759,Z759⟩,Z2278,Z3373,Z4796⟩,⟨⟨(R u7 Z1143 7),(R Z7278 u101 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2487,Z3675,Z5194⟩,⟨⟨(R u1 Z1672 1),(R (R Z7674 u85 85) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,Z3879,(R Z5467 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5548,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u100 Z1848 100),(R u126 Z2800 126),(R u69 (R Z4064 u27 27) 69)⟩,⟨⟨Z574,(R Z6661 u101 101),Z574,Z574⟩,Z2180,(R u127 (R u121 Z3045 121) 127),(R u69 Z4548 69)⟩,⟨⟨(R (R (R Z911 u66 66) u81 81) u84 84),(R Z6990 u70 70),(R (R (R Z911 u66 66) u81 81) u84 84),(R (R (R Z911 u66 66) u81 81) u84 84)⟩,(R (R (R Z2346 u77 77) u101 101) u125 125),Z3443,Z4891⟩,⟨⟨(R (R Z1337 u92 92) u94 94),(R (R Z7377 u77 77) u101 101),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2585,Z3756,(R Z5321 u27 27)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5730,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1885,(R u127 Z2853 127),(R u69 Z4220 69)⟩,⟨⟨Z652,(R Z6822 u85 85),Z652,Z652⟩,Z2232,(R Z3121 u92 92),(R u69 Z4636 69)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z7063 u77 77),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u126 Z2384 126),Z3521,(R Z4956 u27 27)⟩,⟨⟨Z1461,(R Z7477 u101 101),Z1461,Z1461⟩,Z2657,Z3803,Z5375⟩⟩,⟨⟨⟨Z459,Z5777,Z459,Z459⟩,(R u7 Z1981 7),(R Z2925 u128 128),(R u69 Z4296 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R (R Z6889 u70 70) u85 85),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,Z2255,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u69 Z4716 69)⟩,⟨⟨Z1088,(R Z7158 u101 101),Z1088,Z1088⟩,(R u127 Z2439 127),Z3610,Z5018⟩,⟨⟨Z1553,(R Z7599 u101 101),Z1553,Z1553⟩,(R Z2687 u36 36),Z3860,(R Z5422 u27 27)⟩⟩,⟨⟨⟨Z529,Z5858,Z529,Z529⟩,(R (R Z2080 u72 72) u103 103),(R u121 Z2957 121),(R u69 Z4384 69)⟩,⟨⟨Z780,(R (R Z6925 u70 70) u77 77),Z780,Z780⟩,(R u100 Z2283 100),Z3380,(R Z4806 u27 27)⟩,⟨⟨(R u20 Z1195 20),(R (R Z7295 u77 77) u85 85),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R Z2505 u128 128),Z3692,Z5201⟩,⟨⟨Z1729,(R Z7706 u101 101),Z1729,Z1729⟩,Z2744,(R u69 Z3976 69),(R Z5475 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5488 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u100 Z1752 100),(R Z7770 u101 101),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2772,(R u69 Z4008 69)⟩,⟨⟨Z547,(R Z6005 u101 101),Z547,Z547⟩,(R u57 Z2095 57),(R u62 (R u57 Z2966 57) 62),(R u69 Z4408 69)⟩,⟨⟨(R u96 Z800 96),(R Z6939 u70 70),(R u96 Z800 96),(R u96 Z800 96)⟩,Z2295,Z3388,Z4856⟩,⟨⟨(R u57 Z1253 57),(R (R Z7308 u77 77) u85 85),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u57 Z2515 57),Z3712,Z5262⟩⟩,⟨⟨⟨Z261,Z5573,Z261,Z261⟩,(R u100 Z1860 100),(R u126 Z2812 126),(R u69 Z4096 69)⟩,⟨⟨Z583,(R Z6742 u101 101),Z583,Z583⟩,Z2189,(R u127 (R u121 Z3056 121) 127),(R u69 Z4572 69)⟩,⟨⟨(R Z943 u27 27),(R (R Z7023 u70 70) u101 101),(R Z943 u27 27),(R Z943 u27 27)⟩,(R u62 Z2356 62),Z3456,Z4923⟩,⟨⟨(R Z1388 u92 92),(R Z7397 u77 77),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2612,Z3763,Z5333⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5747,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1925,Z2885,(R u69 Z4240 69)⟩,⟨⟨Z658,(R Z6863 u101 101),Z658,Z658⟩,Z2239,(R u62 Z3192 62),(R u69 Z4660 69)⟩,⟨⟨Z1038,(R Z7076 u101 101),Z1038,Z1038⟩,(R u126 Z2393 126),Z3534,(R Z4962 u27 27)⟩,⟨⟨Z1472,(R Z7510 u85 85),Z1472,Z1472⟩,Z2665,Z3827,Z5387⟩⟩,⟨⟨⟨Z482,Z5799,Z482,Z482⟩,(R u7 Z1992 7),(R u57 Z2940 57),(R u69 (R Z4328 u27 27) 69)⟩,⟨⟨(R u7 Z713 7),(R (R Z6895 u70 70) u101 101),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2271,Z3326,Z4768⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R Z7196 u101 101),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,Z2463,Z3632,Z5033⟩,⟨⟨(R u127 (R u96 Z1586 96) 127),(R Z7635 u85 85),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,Z2703,Z3868,(R Z5457 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5497 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1777,(R Z7786 u101 101),Z1777,Z1777⟩,(R u62 Z2781 62),(R u69 Z4028 69)⟩,⟨⟨(R u28 Z556 28),(R (R Z6245 u77 77) u85 85),(R u28 Z556 28),(R u28 Z556 28)⟩,(R (R Z2131 u73 73) u97 97),(R u126 (R u121 Z2992 121) 126),(R u69 Z4520 69)⟩,⟨⟨(R u1 Z823 1),(R Z6957 u70 70),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2316,Z3417,Z4863⟩,⟨⟨(R u121 Z1274 121),(R Z7328 u77 77),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2535 121),Z3719,Z5299⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5582,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u100 Z1865 100),(R u126 Z2818 126),(R u69 Z4112 69)⟩,⟨⟨(R Z596 u92 92),(R (R Z6773 u77 77) u101 101),(R Z596 u92 92),(R Z596 u92 92)⟩,Z2215,(R u121 Z3060 121),(R u69 Z4596 69)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R Z7047 u101 101),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R u62 Z2364 62),Z3471,Z4942⟩,⟨⟨(R Z1392 u92 92),(R Z7438 u101 101),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2623,Z3780,Z5363⟩⟩,⟨⟨⟨Z446,Z5758,Z446,Z446⟩,Z1945,(R Z2904 u64 64),(R u69 Z4260 69)⟩,⟨⟨Z664,(R Z6872 u101 101),Z664,Z664⟩,Z2243,(R u126 Z3205 126),(R u69 Z4680 69)⟩,⟨⟨Z1076,(R Z7083 u85 85),Z1076,Z1076⟩,Z2402,Z3585,Z5002⟩,⟨⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R Z7555 u101 101),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,Z2671,Z3833,Z5400⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),Z5835,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z2044,(R u57 Z2945 57),(R u69 (R Z4344 u27 27) 69)⟩,⟨⟨(R u7 Z722 7),(R Z6900 u70 70),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2275,Z3351,Z4790⟩,⟨⟨(R u7 Z1132 7),(R Z7259 u101 101),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2478 u64 64),Z3647,Z5045⟩,⟨⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R Z7661 u85 85) u101 101),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,(R Z2714 u84 84),Z3876,(R Z5464 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z7837 u101 101),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u62 Z2789 62),(R u69 Z4044 69)⟩,⟨⟨(R u28 Z565 28),Z6395,(R u28 Z565 28),(R u28 Z565 28)⟩,Z2161,Z3018,(R u69 Z4540 69)⟩,⟨⟨(R u20 Z879 20),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R Z2342 u101 101) u125 125),Z3427,Z4874⟩,⟨⟨Z1313,(R (R Z7347 u77 77) u101 101),Z1313,Z1313⟩,Z2560,Z3738,(R Z5317 u27 27)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5715,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1870 100),Z2837,(R u69 Z4200 69)⟩,⟨⟨(R Z620 u5 5),(R Z6812 u101 101),(R Z620 u5 5),(R Z620 u5 5)⟩,Z2224,(R Z3118 u128 128),(R u69 Z4624 69)⟩,⟨⟨(R u20 Z980 20),(R Z7060 u77 77),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u126 Z2377 126),Z3505,Z4949⟩,⟨⟨(R u28 (R u20 Z1414 20) 28),(R Z7474 u101 101),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2646,Z3786,Z5367⟩⟩,⟨⟨⟨Z456,Z5766,Z456,Z456⟩,(R (R Z1973 u70 70) u101 101),Z2911,(R u69 Z4284 69)⟩,⟨⟨Z678,(R Z6886 u70 70),Z678,Z678⟩,Z2249,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u69 Z4700 69)⟩,⟨⟨Z1082,(R (R Z7112 u85 85) u101 101),Z1082,Z1082⟩,Z2428,Z3606,Z5013⟩,⟨⟨(R u62 Z1518 62),(R Z7582 u101 101),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u20 Z2679 20),Z3854,Z5409⟩⟩,⟨⟨⟨Z515,Z5854,Z515,Z515⟩,(R u100 Z2068 100),(R u121 Z2952 121),(R u69 (R Z4360 u27 27) 69)⟩,⟨⟨Z769,(R (R Z6918 u70 70) u77 77),Z769,Z769⟩,(R u100 Z2279 100),Z3375,(R Z4802 u27 27)⟩,⟨⟨(R u7 Z1145 7),(R Z7281 u101 101),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2495,Z3677,Z5197⟩,⟨⟨Z1680,(R (R Z7676 u85 85) u101 101),Z1680,Z1680⟩,Z2740,Z3881,(R Z5469 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5549,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u100 Z1849 100),(R u126 Z2803 126),(R u69 Z4068 69)⟩,⟨⟨Z576,(R Z6713 u70 70),Z576,Z576⟩,Z2183,(R u121 Z3046 121),(R u69 Z4556 69)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R (R Z7003 u70 70) u101 101),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3445,Z4892⟩,⟨⟨(R Z1339 u94 94),(R (R Z7383 u77 77) u101 101),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2586,Z3759,(R Z5322 u27 27)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5736,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1888,(R u127 Z2856 127),(R u69 Z4224 69)⟩,⟨⟨Z653,(R (R Z6823 u85 85) u101 101),Z653,Z653⟩,Z2233,(R u62 (R u57 Z3129 57) 62),(R u69 Z4640 69)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R Z7064 u77 77),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u126 Z2386 126),Z3522,(R Z4957 u27 27)⟩,⟨⟨Z1464,(R Z7489 u85 85),Z1464,Z1464⟩,Z2658,Z3805,Z5377⟩⟩,⟨⟨⟨Z461,Z5784,Z461,Z461⟩,(R u7 Z1984 7),(R Z2930 u128 128),(R u69 Z4300 69)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R Z6890 u70 70),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,Z2258,Z3317,(R u69 Z4724 69)⟩,⟨⟨Z1098,Z7168,Z1098,Z1098⟩,(R (R Z2449 u79 79) u103 103),Z3611,Z5019⟩,⟨⟨(R (R Z1574 u27 27) u32 32),(R Z7612 u101 101),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2693,Z3861,(R Z5423 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z5860,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,Z2083,(R u121 Z2961 121),(R u69 Z4392 69)⟩,⟨⟨(R Z782 u32 32),(R (R (R Z6926 u70 70) u77 77) u101 101),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u100 Z2285 100),Z3382,(R Z4807 u27 27)⟩,⟨⟨(R u96 Z1223 96),(R Z7300 u77 77),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R Z2506 u128 128),Z3696,Z5203⟩,⟨⟨Z1732,(R Z7712 u101 101),Z1732,Z1732⟩,(R (R Z2767 u85 85) u125 125),(R u69 Z3984 69),(R Z5478 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5490 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1755,(R Z7782 u101 101),Z1755,Z1755⟩,(R u62 Z2774 62),(R u69 Z4012 69)⟩,⟨⟨(R u28 Z549 28),(R Z6007 u101 101),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z2112 121),(R u62 (R u57 Z2970 57) 62),(R u69 Z4412 69)⟩,⟨⟨(R u96 Z803 96),(R (R Z6940 u70 70) u101 101),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2304,Z3390,Z4857⟩,⟨⟨(R u57 Z1254 57),(R Z7309 u77 77),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2516 57),Z3713,Z5264⟩⟩,⟨⟨⟨Z264,Z5574,Z264,Z264⟩,(R u100 Z1861 100),(R u126 Z2813 126),(R u69 Z4100 69)⟩,⟨⟨Z587,Z6749,Z587,Z587⟩,Z2198,(R u127 (R u121 Z3057 121) 127),(R u69 Z4576 69)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R Z7024 u70 70) u101 101),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R u62 Z2358 62),Z3458,(R Z4937 u27 27)⟩,⟨⟨(R Z1389 u92 92),(R Z7405 u101 101),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2613,Z3775,Z5335⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5748,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1928,(R Z2899 u64 64),(R u69 Z4244 69)⟩,⟨⟨Z660,(R Z6869 u101 101),Z660,Z660⟩,Z2240,(R u62 Z3193 62),(R u69 Z4664 69)⟩,⟨⟨(R Z1046 u5 5),Z7077,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u126 Z2394 126),Z3563,(R Z4963 u27 27)⟩,⟨⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z7519,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2666,Z3828,Z5394⟩⟩,⟨⟨⟨Z485,Z5800,Z485,Z485⟩,(R u7 Z1995 7),(R u57 Z2941 57),(R u69 (R Z4332 u27 27) 69)⟩,⟨⟨(R u7 Z716 7),(R Z6896 u70 70),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2272,Z3328,Z4785⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R Z7221 u101 101),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,Z2472,Z3635,Z5034⟩,⟨⟨(R u96 Z1640 96),(R (R Z7637 u85 85) u101 101),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u100 Z2704 100),Z3873,(R Z5460 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5503 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1787 u36 36),(R Z7805 u101 101),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 Z2783 62),(R u69 Z4032 69)⟩,⟨⟨(R u28 Z558 28),(R (R Z6269 u77 77) u101 101),(R u28 Z558 28),(R u28 Z558 28)⟩,Z2151,(R u126 (R u121 Z2996 121) 126),(R u69 Z4524 69)⟩,⟨⟨Z864,(R (R Z6965 u70 70) u101 101),Z864,Z864⟩,Z2318,Z3422,Z4865⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z7330 u77 77),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R u121 Z2538 121),Z3733,Z5300⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5584,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u100 Z1866 100),Z2825,(R u69 Z4116 69)⟩,⟨⟨(R Z597 u92 92),(R Z6775 u77 77),(R Z597 u92 92),(R Z597 u92 92)⟩,Z2217,Z3071,(R u69 Z4600 69)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R Z7053 u77 77),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R u62 Z2365 62),Z3472,Z4944⟩,⟨⟨(R u28 (R u20 Z1408 20) 28),(R Z7455 u101 101),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2632,Z3782,Z5364⟩⟩,⟨⟨⟨Z447,Z5759,Z447,Z447⟩,Z1948,Z2907,(R u69 Z4272 69)⟩,⟨⟨Z675,(R Z6873 u101 101),Z675,Z675⟩,Z2245,(R u126 Z3207 126),(R u69 Z4684 69)⟩,⟨⟨Z1077,Z7084,Z1077,Z1077⟩,Z2403,Z3586,Z5005⟩,⟨⟨(R u62 Z1507 62),(R Z7556 u101 101),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u20 Z2673 20),Z3835,Z5405⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5841,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z2051 u36 36),(R u57 Z2946 57),(R u69 (R Z4348 u27 27) 69)⟩,⟨⟨(R u7 Z723 7),(R (R Z6901 u70 70) u77 77),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z2276 100),Z3353,Z4792⟩,⟨⟨(R u7 Z1137 7),(R Z7266 u101 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2480 u64 64),Z3651,Z5051⟩,⟨⟨(R u1 Z1663 1),(R (R Z7667 u85 85) u101 101),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,Z3877,(R Z5465 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5540,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u100 Z1845 100),(R Z7842 u101 101),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 Z2790 62),(R u69 Z4056 69)⟩,⟨⟨(R u28 Z566 28),Z6443,(R u28 Z566 28),(R u28 Z566 28)⟩,Z2167,(R u57 Z3020 57),(R u69 Z4544 69)⟩,⟨⟨Z882,(R (R Z6980 u70 70) u85 85),Z882,Z882⟩,(R (R Z2344 u77 77) u125 125),Z3428,Z4881⟩,⟨⟨Z1322,(R (R Z7364 u77 77) u101 101),Z1322,Z1322⟩,Z2581,Z3739,(R Z5318 u27 27)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5719,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1876,Z2838,(R u69 Z4212 69)⟩,⟨⟨(R Z621 u5 5),Z6814,(R Z621 u5 5),(R Z621 u5 5)⟩,Z2226,(R (R Z3119 u92 92) u128 128),(R u69 Z4628 69)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R Z7061 u77 77),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u126 Z2380 126),Z3517,(R Z4952 u27 27)⟩,⟨⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z7475 u101 101),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,Z2649,Z3797,Z5370⟩⟩,⟨⟨⟨Z457,Z5771,Z457,Z457⟩,(R (R Z1974 u70 70) u101 101),Z2914,(R u69 Z4288 69)⟩,⟨⟨Z691,(R Z6887 u70 70),Z691,Z691⟩,Z2252,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u69 Z4704 69)⟩,⟨⟨Z1084,(R Z7122 u101 101),Z1084,Z1084⟩,(R u127 Z2430 127),Z3608,Z5014⟩,⟨⟨(R u62 Z1519 62),Z7584,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u20 Z2681 20),Z3858,(R Z5420 u27 27)⟩⟩,⟨⟨⟨(R Z517 u27 27),Z5855,(R Z517 u27 27),(R Z517 u27 27)⟩,Z2070,(R u121 Z2955 121),(R u69 (R Z4364 u27 27) 69)⟩,⟨⟨Z771,(R (R (R Z6920 u70 70) u77 77) u85 85),Z771,Z771⟩,Z2281,Z3376,(R Z4803 u27 27)⟩,⟨⟨(R u7 Z1146 7),(R Z7293 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2501 u128 128),Z3689,Z5199⟩,⟨⟨Z1712,(R Z7682 u85 85),Z1712,Z1712⟩,Z2741,(R u69 (R Z3914 u27 27) 69),(R Z5471 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z158 20),Z5562,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u100 Z1851 100),(R u126 Z2806 126),(R u69 Z4080 69)⟩,⟨⟨Z577,(R (R Z6725 u70 70) u101 101),Z577,Z577⟩,Z2185,(R u121 Z3047 121),(R u69 Z4560 69)⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),(R (R Z7010 u70 70) u101 101),(R (R (R Z914 u66 66) u81 81) u84 84),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,Z2348,Z3446,Z4899⟩,⟨⟨(R (R Z1340 u92 92) u94 94),(R (R Z7384 u77 77) u101 101),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2607,Z3760,(R Z5324 u27 27)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5739,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1894 u5 5),(R u127 Z2862 127),(R u69 Z4228 69)⟩,⟨⟨Z654,(R Z6833 u101 101),Z654,Z654⟩,Z2236,(R u62 (R u57 Z3130 57) 62),(R u69 Z4644 69)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z7068,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u126 Z2388 126),Z3524,(R Z4958 u27 27)⟩,⟨⟨Z1469,Z7490,Z1469,Z1469⟩,Z2662,Z3806,Z5379⟩⟩,⟨⟨⟨Z462,Z5786,Z462,Z462⟩,(R u7 Z1986 7),(R u57 Z2933 57),(R u69 Z4304 69)⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R Z6892 u70 70),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,Z2261,Z3319,Z4741⟩,⟨⟨Z1101,(R Z7173 u77 77),Z1101,Z1101⟩,Z2454,Z3613,Z5021⟩,⟨⟨(R (R (R Z1578 u27 27) u32 32) u63 63),(R Z7619 u101 101),(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,Z2694,Z3862,(R Z5424 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z5864,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,(R u57 Z2086 57),(R u121 Z2962 121),(R u69 Z4396 69)⟩,⟨⟨(R Z783 u32 32),(R (R Z6928 u70 70) u77 77),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u100 Z2286 100),Z3384,(R Z4811 u27 27)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z7301 u77 77) u101 101),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2507,Z3707,Z5205⟩,⟨⟨(R Z1734 u36 36),(R Z7718 u101 101),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2769 u85 85) u101 101) u125 125),(R u69 Z3988 69),(R Z5479 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5495 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7783 u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u62 Z2777 62),(R u69 Z4020 69)⟩,⟨⟨(R u28 Z552 28),(R Z6095 u70 70),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u121 Z2115 121),(R u62 (R u57 Z2971 57) 62),(R u69 Z4416 69)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z6942 u70 70),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,Z2310,Z3413,Z4859⟩,⟨⟨(R u121 Z1265 121),(R Z7317 u77 77),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2518 57),Z3715,Z5265⟩⟩,⟨⟨⟨Z267,Z5575,Z267,Z267⟩,(R u100 Z1863 100),(R u126 Z2815 126),(R u69 Z4104 69)⟩,⟨⟨(R Z593 u92 92),(R Z6758 u101 101),(R Z593 u92 92),(R Z593 u92 92)⟩,Z2210,(R u121 Z3058 121),(R u69 Z4580 69)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z7025 u70 70) u101 101),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R u62 Z2360 62),Z3469,Z4938⟩,⟨⟨(R Z1390 u92 92),(R Z7417 u101 101),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2618,Z3776,Z5336⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5750,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1931,(R Z2900 u64 64),(R u69 Z4248 69)⟩,⟨⟨Z661,(R Z6870 u101 101),Z661,Z661⟩,Z2241,(R (R u62 Z3194 62) u64 64),(R u69 Z4668 69)⟩,⟨⟨(R Z1047 u5 5),Z7078,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2396,Z3566,Z4976⟩,⟨⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z7520,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,Z2668,Z3829,Z5397⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5821,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u7 Z1996 7),(R u57 Z2942 57),(R u69 (R Z4336 u27 27) 69)⟩,⟨⟨(R u7 Z719 7),(R Z6897 u70 70),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z2273 100),Z3335,Z4788⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z7225,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,(R Z2475 u64 64),Z3644,Z5040⟩,⟨⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z7638 u85 85),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,(R u100 Z2706 100),Z3874,(R Z5461 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5504 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1788 u36 36),(R Z7833 u101 101),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 Z2786 62),(R u69 Z4036 69)⟩,⟨⟨(R u28 Z560 28),(R (R Z6271 u77 77) u101 101),(R u28 Z560 28),(R u28 Z560 28)⟩,Z2157,(R u126 (R u121 Z2997 121) 126),(R u69 Z4528 69)⟩,⟨⟨(R u20 Z875 20),(R Z6969 u70 70),(R u20 Z875 20),(R u20 Z875 20)⟩,Z2319,Z3424,Z4866⟩,⟨⟨Z1288,(R (R Z7334 u77 77) u85 85),Z1288,Z1288⟩,(R u121 Z2544 121),Z3735,(R Z5313 u27 27)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5710,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u100 Z1868 100),Z2826,(R u69 Z4192 69)⟩,⟨⟨Z609,(R Z6787 u101 101),Z609,Z609⟩,Z2220,(R u28 Z3091 28),(R u69 Z4612 69)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z7054 u77 77),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R u62 Z2367 62),Z3473,Z4945⟩,⟨⟨(R u28 (R u20 Z1409 20) 28),(R Z7462 u101 101),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2635,Z3783,Z5365⟩⟩,⟨⟨⟨Z452,Z5761,Z452,Z452⟩,Z1949,Z2908,(R u69 Z4276 69)⟩,⟨⟨Z676,(R Z6884 u70 70),Z676,Z676⟩,Z2246,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R u69 Z4688 69)⟩,⟨⟨Z1078,(R Z7089 u101 101),Z1078,Z1078⟩,Z2405,Z3589,Z5010⟩,⟨⟨(R u62 Z1509 62),(R (R Z7572 u85 85) u101 101),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u20 Z2675 20),Z3837,Z5406⟩⟩,⟨⟨⟨Z493,Z5848,Z493,Z493⟩,(R Z2052 u36 36),(R u57 Z2947 57),(R u69 (R Z4352 u27 27) 69)⟩,⟨⟨Z758,(R (R Z6911 u70 70) u101 101),Z758,Z758⟩,(R u100 Z2277 100),Z3372,Z4794⟩,⟨⟨(R u7 Z1141 7),(R Z7272 u101 101),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2484,Z3663,Z5054⟩,⟨⟨(R u1 Z1666 1),(R (R Z7673 u85 85) u101 101),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2729,Z3878,(R Z5466 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5542,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u100 Z1846 100),(R u62 Z2792 62),(R u69 Z4060 69)⟩,⟨⟨Z573,(R Z6653 u101 101),Z573,Z573⟩,Z2169,(R u57 Z3021 57),Z4545⟩,⟨⟨Z908,(R (R Z6986 u70 70) u101 101),Z908,Z908⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3441,Z4887⟩,⟨⟨(R (R Z1336 u92 92) u94 94),(R (R Z7371 u77 77) u101 101),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2582,Z3754,(R Z5320 u27 27)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5729,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1879,Z2852,(R u69 Z4216 69)⟩,⟨⟨(R Z623 u5 5),(R Z6818 u85 85),(R Z623 u5 5),(R Z623 u5 5)⟩,Z2228,(R (R Z3120 u92 92) u128 128),(R u69 Z4632 69)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R (R Z7062 u77 77) u101 101),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u126 Z2382 126),Z3519,(R Z4955 u27 27)⟩,⟨⟨Z1455,(R Z7476 u101 101),Z1455,Z1455⟩,Z2652,Z3801,Z5373⟩⟩,⟨⟨⟨Z458,Z5772,Z458,Z458⟩,(R (R Z1975 u70 70) u101 101),Z2923,(R u69 Z4292 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z6888 u70 70),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,Z2254,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u69 Z4712 69)⟩,⟨⟨Z1086,(R Z7139 u101 101),Z1086,Z1086⟩,(R u127 Z2433 127),Z3609,Z5016⟩,⟨⟨(R u62 Z1520 62),Z7586,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u20 Z2684 20),Z3859,(R Z5421 u27 27)⟩⟩,⟨⟨⟨(R Z518 u27 27),Z5857,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u100 Z2073 100),(R u121 Z2956 121),(R u69 Z4380 69)⟩,⟨⟨(R Z779 u32 32),(R (R Z6921 u70 70) u77 77),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u100 Z2282 100),Z3378,(R Z4804 u27 27)⟩,⟨⟨Z1182,(R Z7294 u77 77),Z1182,Z1182⟩,(R Z2503 u128 128),Z3691,Z5200⟩,⟨⟨Z1717,(R Z7687 u85 85),Z1717,Z1717⟩,Z2743,(R u69 Z3966 69),(R Z5474 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z5564,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u100 Z1854 100),(R u126 Z2807 126),(R u69 Z4084 69)⟩,⟨⟨Z579,Z6731,Z579,Z579⟩,Z2186,(R u121 Z3048 121),(R u69 Z4564 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z7016 u70 70) u101 101),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u62 Z2351 62),Z3447,Z4901⟩,⟨⟨Z1378,(R (R Z7385 u77 77) u101 101),Z1378,Z1378⟩,Z2608,Z3761,Z5329⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5740,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1897 u5 5),(R (R Z2874 u87 87) u103 103),(R u69 Z4232 69)⟩,⟨⟨Z655,Z6835,Z655,Z655⟩,Z2237,(R u62 (R u57 Z3131 57) 62),(R u69 Z4652 69)⟩,⟨⟨Z1028,(R Z7070 u85 85),Z1028,Z1028⟩,(R u126 Z2390 126),Z3530,(R Z4959 u27 27)⟩,⟨⟨Z1470,(R Z7495 u101 101),Z1470,Z1470⟩,Z2663,Z3808,Z5383⟩⟩,⟨⟨⟨Z478,Z5793,Z478,Z478⟩,(R u7 Z1987 7),(R u57 Z2938 57),(R u69 Z4308 69)⟩,⟨⟨(R u7 Z707 7),(R Z6893 u70 70),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2269,Z3323,Z4744⟩,⟨⟨Z1102,(R (R Z7176 u77 77) u85 85),Z1102,Z1102⟩,Z2459,Z3620,Z5026⟩,⟨⟨(R u96 Z1580 96),(R Z7620 u101 101),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u100 Z2695 100),Z3863,(R Z5425 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z5866,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,(R u57 Z2089 57),(R u121 Z2963 121),(R u69 Z4400 69)⟩,⟨⟨(R u96 Z796 96),(R Z6932 u70 70),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u100 Z2288 100),Z3385,Z4824⟩,⟨⟨Z1235,(R Z7303 u77 77),Z1235,Z1235⟩,(R u57 Z2509 57),Z3708,Z5206⟩,⟨⟨(R u100 Z1749 100),(R Z7719 u101 101),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2770 u85 85) u101 101) u125 125),(R u69 (R Z3992 u27 27) 69),(R Z5482 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15574 ok15574)
