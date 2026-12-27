import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s36202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 936857586492899398) (lf 90117)) (node (lf 53330676293663) (lf 1117021359509012586) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 1745053) (lf 101165808132128) (lf 1745053) (lf 1745053))) (node (node (lf 221195) (lf 3539285) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 8486466127796380549144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369781444) (lf 765686709349597192) (lf 15369781444) (lf 15369781444))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 8634040102376557953088) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 936849886958714892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954912905) (lf 918836587625283642) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577388695) (lf 1008923970718318632) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 8634103159368411021388) (lf 1761367) (lf 1761367)) (node (lf 16712122552) (lf 6493992592248802672672) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 864774695634141208) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 7379535399074901999670) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 6051162634893771505672) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 918828892453707908) (lf 3408225) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670217) (lf 963856087935942684) (lf 3288670217) (lf 3288670217)) (node (lf 114362699792520) (lf 8486403096093294919738) (lf 114362699792520) (lf 114362699792520)) (node (lf 135805726941383) (lf 909801897425715208) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321931657363) (lf 1008889888475185176) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 918834384642424872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 8043699260418551283784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 6125039689778361270292) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421711769747) (lf 918844284206678088) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104750433446215706) (lf 1053968763756265512) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 999917328870719638) (lf 8634085149367948017748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 7379517368183718068248) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 8265042165009354391606) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457315872) (lf 6051207670890045292552) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433735) (lf 3391851) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 7379517370382741323804) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 981897982156300482) (lf 8486529196882861523002) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121000009) (lf 666609716570521612) (lf 8121000009) (lf 8121000009))) (node (node (lf 84023517438318590189256710) (lf 1116978478555529244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 918839882200645672) (lf 1466531) (lf 1466531)) (node (lf 123709085524113) (lf 8486466154184659615816) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 6272631657866327261206) (lf 679987) (lf 679987))) (node (node (lf 33537051025429) (lf 1026932874287022156) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581239) (lf 8633913990591875072044) (lf 1581239) (lf 1581239)) (node (lf 66526963769429) (lf 9150621006130030886998) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 792724799788285990) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 7896107267041817853976) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 8634031089679745056822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 7896107269240841109532) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 7896125303430559924288) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407411962027) (lf 6272613637970259607564) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 18143619768341) (lf 954857688062918700) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396146124410372118) (lf 1053952271081603112) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 6493974574551758274586) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 1035945568885194763) (lf 2214846487) (lf 2214846487)) (node (lf 12953526433) (lf 7822338316140471222316) (lf 12953526433) (lf 12953526433)) (node (lf 14967070923) (lf 9150621013826612281444) (lf 14967070923) (lf 14967070923)) (node (lf 3277079) (lf 792726998811541546) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 114361558040656) (lf 155659)) (node (lf 53330676293657) (lf 6862891440528599253016) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 8486484153190006341676) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690034775) (lf 91267720216614) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035927981061849222) (lf 9150593950447406153752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973352521) (lf 9150620988537844842550) (lf 5973352521) (lf 5973352521)) (node (lf 15369535652) (lf 882806691161735176) (lf 15369535652) (lf 15369535652))) (node (node (lf 12013723795) (lf 117656804573195) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 864785690750451752) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 8634058116775067467840) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 7674737324360576057356) (lf 16040943847) (lf 16040943847))) (node (node (lf 6789122479188201341064) (lf 1035930175722176523) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 1008926169741606952) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 9150639015030982262860) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 747685504979615776) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 963853888912687128) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935))) (node (node (lf 253963) (lf 3539297) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 1035913683047612444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829040083011) (lf 8412634134196832010298) (lf 58829040083011) (lf 58829040083011)) (node (lf 1108016365720846534) (lf 5534689831825006821388) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10537345173) (lf 1053925884748972056) (lf 10537345173) (lf 10537345173)) (node (lf 11879702701) (lf 1035927976698888232) (lf 11879702701) (lf 11879702701)) (node (lf 12396576851988690042896) (lf 8633995070778330677320) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1949872) (lf 101165002588180) (lf 1949872) (lf 1949872))) (node (node (lf 120407194820755) (lf 1008916276754251848) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824091) (lf 7527091331768779194412) (lf 12550824091) (lf 12550824091)) (node (lf 9076798001593970114710) (lf 9150611997831264501844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 8191102056431446442020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 9150404799263056248856) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321377) (lf 675614716802023432) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695919) (lf 3539307) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 9150620990736868098106) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1621351947657871400) (lf 5903633720499123699724) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 87421443301523) (lf 112159246352424) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 1008911876090232872) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8412697192288196706376) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 747680007421476886) (lf 2023603) (lf 2023603))) (node (node (lf 10478020867438799962124) (lf 1117004865827602439) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1532079) (lf 8486367059599694495788) (lf 1532079) (lf 1532079)) (node (lf 66526426865689) (lf 8486529214475047567450) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15369281669) (lf 8486403077401597247512) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 8412679167994082541622) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 738665111585325064) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3424633) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8486403079600620503068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 8486421113790339317824) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139946) (lf 738667310608580620) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 48930482233367) (lf 1053936879865249836) (lf 48930482233367) (lf 48930482233367)) (node (lf 1396180759362191382) (lf 1026932871938015272) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 828753601236353050) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8412634126500250615852) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 792708309462679560) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7674737340853250474026) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 909834882774548548) (lf 548883)) (node (lf 87046201075363972919787536) (lf 7822122132363240767512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 8634085127377715462188) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756520526) (lf 108859906261062) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (node (lf 22542605918217) (lf 8634112137980363456536) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 8486367067296275890234) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 101164197281800) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 774702707851493400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 963864884028997672) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 1958119) (lf 5903633724897170210836) (lf 1958119) (lf 1958119))) (node (node (lf 828750302635278472) (lf 954868683179196480) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1117012562409111592) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 8486466160781729382484) (lf 122609976631495) (lf 122609976631495)) (node (lf 892989) (lf 891813892027105312) (lf 892989) (lf 892989)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 1035911484024356888) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670172896167502018) (lf 8265006136212335362102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 6124985639985762959368) (lf 14967038111) (lf 14967038111))) (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 7084324429206577840156) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 8265096210403906191418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537312389) (lf 900805696441352220) (lf 10537312389) (lf 10537312389)) (node (lf 11879686289) (lf 900822184887795752) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 8265096218100487585864) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 891794095985967124) (lf 958563) (lf 958563))) (node (node (lf 981886983952629915) (lf 1026930672914726923) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124077) (lf 8412535047308448284716) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603545) (lf 9150566962934502342742) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 882795692824231972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 7822284261949826400280) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 8486421108292781178934) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859683) (lf 693629115311538184) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8412553052910864777244) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7896107289032050409536) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930565173291) (lf 6493929530858903093260) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 118209782161559) (lf 123154362794024) (lf 118209782161559) (lf 118209782161559)) (node (lf 12013838485) (lf 1116998268757737512) (lf 12013838485) (lf 12013838485)) (node (lf 5839151123) (lf 8412724213885960978504) (lf 5839151123) (lf 5839151123)) (node (lf 135255098540210) (lf 7305793441184017317910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537361557) (lf 1008922873824018516) (lf 10537361557) (lf 10537361557)) (node (lf 864793395251757214) (lf 7822320301741961707564) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 66526426767385) (lf 9150621008329054142554) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 7453376409769309945894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014209030) (lf 3260753) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 30239724216359) (lf 7896161310237346398232) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 8265123229802647207990) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 9150539909450900865052) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432077) (lf 8043735284817523802176) (lf 14027432077) (lf 14027432077)) (node (lf 7315742797) (lf 8191102043237306908684) (lf 7315742797) (lf 7315742797))) (node (node (lf 48930482233353) (lf 954863185621057590) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639127) (lf 963886874261880872) (lf 12416639127) (lf 12416639127)) (node (lf 12544308436063486623764) (lf 8265105227498765598796) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023607) (lf 7453277323980437848090) (lf 2023607) (lf 2023607))) (node (node (lf 14966595743) (lf 1035951066443415563) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 1843419) (lf 720652914447876108) (lf 1843419) (lf 1843419)) (node (lf 3326235) (lf 882802289893998640) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 936857580050448454) (lf 1204357)) (node (lf 123705863954585) (lf 9150287705672744402968) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115941660810297348) (lf 9150611975841031946284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12913153249393488019486) (lf 130850138996824) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 774704907479523460) (lf 3277151) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2751782921) (lf 837755296490520604) (lf 2751782921) (lf 2751782921)) (node (lf 114362699792580) (lf 7896107285733515526202) (lf 114362699792580) (lf 114362699792580)) (node (lf 65427854647335) (lf 882780299661443080) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 46731190509573) (lf 918817895927611416) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416605737) (lf 1035922479140667432) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 9150620994035402981440) (lf 16040714443) (lf 16040714443)) (node (lf 1958063) (lf 6051225691885624573972) (lf 1958063) (lf 1958063))) (node (node (lf 85231410240267290920763402) (lf 1035933476472012864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 1117015860944044072) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 8634058127770183745620) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023647) (lf 891800693055733792) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 7822194189957278826520) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018337) (lf 7305577260705321746440) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1302673) (lf 3228009) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 8412490002516081475612) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 6913040425) (lf 7231790286609372577804) (lf 6913040425) (lf 6913040425))) (node (node (lf 1237015) (lf 981870489734168604) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1035930175722176552) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 9150539933640156676168) (lf 114912724066449) (lf 114912724066449)) (node (lf 974899) (lf 828747003898052630) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 1117002666804314123) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094009373) (lf 7379535393577343860780) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882121) (lf 9150593984532266614870) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 55528357437477) (lf 8412580072309605793816) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 8043735279319965663286) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913024035) (lf 828750301493461000) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 8486367050803601473564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 8486403099391829803072) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609002) (lf 7305604284502109274124) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7896026202252887867526) (lf 136348502523944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101167016476820) (lf 981894675969933352) (lf 101167016476820) (lf 101167016476820)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 936831191771381782) (lf 2023543) (lf 2023543))) (node (node (lf 10537312397) (lf 1117009264881107028) (lf 10537312397) (lf 10537312397)) (node (lf 1441187618913386528) (lf 8412616112101741101100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765696389844703002650) (lf 9150612004428334268512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540203047) (lf 8486457120597125791768) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 9150566945342316298294) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 8191102041038283653128) (lf 7315693637) (lf 7315693637))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 8486511165991677591580) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 8634031095177303195712) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 828759097855049740) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462613) (lf 1035927978913873974) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388631) (lf 1035944469373550632) (lf 12282388631) (lf 12282388631)) (node (lf 14295916693) (lf 9150566957436944203852) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 7674737332057157451802) (lf 2039929) (lf 2039929))) (node (node (lf 1302679) (lf 1117018060974129252) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8634031084182186917932) (lf 15235326147) (lf 15235326147)) (node (lf 1843413) (lf 82471627194390) (lf 1843413) (lf 1843413)) (node (lf 3473693) (lf 891820490707484740) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 108863999901766) (lf 155653)) (node (lf 35736342732825) (lf 702645107438092312) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 1679517) (lf 101165808181280) (lf 1679517) (lf 1679517))) (node (node (lf 352267) (lf 3359063) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 9150548914451132366872) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 8634103147273783115830) (lf 5973286981) (lf 5973286981)) (node (lf 15369781412) (lf 828759097586614280) (lf 15369781412) (lf 15369781412))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 9150620974244193681436) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 9150548936441364922432) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493627121710) (lf 101164465717260) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 101715631349909) (lf 954865384644313146) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 1026938369496236072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122552) (lf 738678305724858400) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 900803493189976088) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 8412553067204515938358) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321431) (lf 6124949611188743929864) (lf 15101321431) (lf 15101321431))) (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 981870486713860124) (lf 1400875) (lf 1400875)) (node (lf 114362699776136) (lf 8633977048683239768122) (lf 114362699776136) (lf 114362699776136)) (node (lf 135805726941351) (lf 936823495189987336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10268876947) (lf 1026904286984699928) (lf 10268876947) (lf 10268876947)) (node (lf 11215908654132681342992) (lf 954863182198259752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 8265060189303468556360) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 828750302298767380) (lf 16040911055) (lf 16040911055))) (node (node (lf 102814874558611) (lf 954873081225707592) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178115550791936065562) (lf 1117019159478976552) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108007568553951382) (lf 9150593983432754987092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 7453232293481722200100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 7822239225953552613400) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8412616117599299239990) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457250336) (lf 6493929528659879837704) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695879) (lf 3441003) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 8264961085922410414108) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228418) (lf 8634103149472806371386) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8120999977) (lf 8191020978444014092300) (lf 8120999977) (lf 8120999977))) (node (node (lf 84023517546404981246148614) (lf 100064618266664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466515) (lf 954868679756480552) (lf 1466515) (lf 1466515)) (node (lf 14027399313) (lf 8634040106774604464200) (lf 14027399313) (lf 14027399313)) (node (lf 111830139851395718072385586) (lf 6493992586751244533782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 1035940073541779532) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581231) (lf 9150422824656682041388) (lf 1581231) (lf 1581231)) (node (lf 53332287332377) (lf 9150639020528540401750) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 8043681219631762702360) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093574) (lf 9150539923744552026166) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 8043699256020504772672) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407411765419) (lf 828750301761896460) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13745439023113) (lf 981879285827190828) (lf 13745439023113) (lf 13745439023113)) (node (lf 1396180759362289702) (lf 1117002666804314152) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14698569923) (lf 9150639012831959007304) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 828750302701420570) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 1117010364392734806) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 7896125292435443646508) (lf 12953460897) (lf 12953460897)) (node (lf 14967070875) (lf 9150639028225121796196) (lf 14967070875) (lf 14967070875)) (node (lf 3293463) (lf 909828291207708714) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 130854232637528) (lf 286731)) (node (lf 53330676293649) (lf 7084252369413516525592) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 8634058105779951190060) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034767) (lf 909820591069544490) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 8486529178191163850776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 9150639002936354357302) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 126452897726475) (lf 14161207443) (lf 14161207443)) (node (lf 1433771) (lf 900814488306286632) (lf 1433771) (lf 1433771)) (node (lf 7449862223) (lf 9150566950839874437184) (lf 7449862223) (lf 7449862223)) (node (lf 1958123) (lf 891789697939456012) (lf 1958123) (lf 1958123))) (node (node (lf 720660063086346376) (lf 1116994971229945914) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719513) (lf 1026940568519524392) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232641372183) (lf 8043744303011894837332) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 828755800662294560) (lf 1007675) (lf 1007675)))) (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 981868287690604568) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070927) (lf 630578720528236552) (lf 14967070927) (lf 14967070927))) (node (node (lf 385035) (lf 3309923) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 1053928081825529884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 8486421110491804434490) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 5682263784414951669772) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268876933) (lf 1116976279532273688) (lf 10268876933) (lf 10268876933)) (node (lf 12953460911) (lf 1053942375476805672) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502259728) (lf 9150503904843137646664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973613744) (lf 7305793440084505690132) (lf 15973613744) (lf 15973613744))) (node (node (lf 120409073868947) (lf 1008916274136809483) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550758555) (lf 7822239236948668891180) (lf 12550758555) (lf 12550758555)) (node (lf 53332287348821) (lf 9150621005030519259220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 765702102512386084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 7379535382582227583000) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7896125297933001785398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025113761) (lf 5903651732698609958920) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 927837191354318982) (lf 3162479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 7084387479601361141788) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9150639005135377612858) (lf 1679437) (lf 1679437)) (node (lf 13282196221107966115880) (lf 6051207673089068548108) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 100615582834835) (lf 116557292929064) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 1026926274868150312) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 8486484168583169130568) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 6494019608349008805910) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799912972) (lf 1117004866834595916) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1532063) (lf 8633941012189639344172) (lf 1532063) (lf 1532063)) (node (lf 66526963769417) (lf 8634103167064992415834) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7453367402570055188518) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 8633977029991542095896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 8486466144289054965814) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 8191093033839028895752) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470564) (lf 8633977032190565351452) (lf 96768634470564) (lf 96768634470564)) (node (lf 13758980293) (lf 8633995066380284166208) (lf 13758980293) (lf 13758980293)) (node (lf 130857655943338) (lf 6494001588452941152268) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 48929945346057) (lf 1116987274648551468) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 1035940071326973992) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 8412670172889455689804) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829787) (lf 1053962168632688730) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8486421102795223040044) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 666609718516678668) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 909828291610361904) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 936856480538820676) (lf 548899)) (node (lf 88521357631641) (lf 8264843990133075312664) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412128261) (lf 9150593961442522431532) (lf 46734412128261) (lf 46734412128261)) (node (lf 105784551419033653416149022) (lf 111058929516618) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 95118293082253) (lf 3539291) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782949) (lf 9150620972045170425880) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1071957875511640072) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 819738704125280280) (lf 1220629) (lf 1220629)) (node (lf 1958063) (lf 981879282806915112) (lf 1958063) (lf 1958063)) (node (lf 16040730831) (lf 8486529200181396406336) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 6124994653782087483412) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302635262088) (lf 963875882433953856) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 1026943867054456872) (lf 136902151184537) (lf 136902151184537)) (node (lf 122609976631447) (lf 8634040113371674230868) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711434936395595836) (lf 909828290536620064) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 1053925882802274328) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7822338331541218279556) (lf 8412580088802280210486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8265145767599913156766) (lf 6493920521460625080328) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 647215) (lf 3457381) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 7379472334386467536924) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233316286277107722) (lf 9150539925943575281722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295474325) (lf 918820094950866972) (lf 14295474325) (lf 14295474325)) (node (lf 12953460881) (lf 963872580610506792) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 8412670170690432434248) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 7674755343157132083220) (lf 958547) (lf 958547))) (node (node (lf 981886983818403986) (lf 1035937874518523976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124061) (lf 8633895976193365557292) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 7896071238244798824472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 8633995060882726027318) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 33538124898317) (lf 9150422815860589019164) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710789) (lf 8043681241621995257920) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564976683) (lf 7305586270103599759372) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 118209782145171) (lf 125353386082344) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416491669) (lf 918844280247222312) (lf 12416491669) (lf 12416491669)) (node (lf 6107586579) (lf 8486511190180933402696) (lf 6107586579) (lf 6107586579)) (node (lf 991349) (lf 882787996242837526) (lf 991349) (lf 991349))) (node (node (lf 10537361549) (lf 1026937272333533268) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 9150639022727563657306) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7674737338654227218470) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187435657) (lf 3293521) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628003282983) (lf 8043735262827291246616) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416071) (lf 8412697182392592056374) (lf 5436416071) (lf 5436416071)) (node (lf 7315693667) (lf 7305658325498614562824) (lf 7315693667) (lf 7315693667))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 8265096213702441074752) (lf 13758931085) (lf 13758931085)) (node (lf 7315742765) (lf 828755799320117260) (lf 7315742765) (lf 7315742765))) (node (node (lf 10330573015638421454868) (lf 963870384875814966) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107859607) (lf 981901273039798312) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 8412679180088710447180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781975) (lf 101165405241370) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8043735273822407524396) (lf 13356277955) (lf 13356277955)) (node (lf 1794261) (lf 76974069055500) (lf 1794261) (lf 1794261)) (node (lf 3375389) (lf 7674737344151785357360) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 999907975236354118) (lf 1335429)) (node (lf 88521223381137) (lf 774702701744554008) (lf 88521223381137) (lf 88521223381137)) (node (lf 112713432342723) (lf 8634112148975479734316) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913148743045081579550) (lf 5460866824533992112136) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918820095555379332) (lf 3318163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786647049) (lf 864776894657396764) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 8043681238323460374586) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10182728842672787832836) (lf 954846692946640920) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 26941055115281) (lf 1053936877918584872) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966972615) (lf 9150639008433912496192) (lf 14966972615) (lf 14966972615)) (node (lf 16040943847) (lf 6125012668180596998164) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590831888008332066826) (lf 1035933474257109003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 1035953265466703912) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068439) (lf 9150566961834990714964) (lf 135804653068439) (lf 135804653068439)) (node (lf 1958111) (lf 999887084515426336) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 7895981166252251250712) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 7822320307239519846454) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332689952801) (lf 7674512142180183867400) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433745) (lf 3309929) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 8633850931400998748188) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439491) (lf 9150566947541339553850) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121016393) (lf 7305577262904345001996) (lf 8121016393) (lf 8121016393))) (node (node (lf 30238650343447) (lf 1026906486007955484) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 1053944574500093992) (lf 3691405347) (lf 3691405347)) (node (lf 15101206733) (lf 8043744296414825070664) (lf 15101206733) (lf 15101206733)) (node (lf 1007699) (lf 828750302432985110) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236557) (lf 954875280248963148) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542831) (lf 8264979109117012951084) (lf 12953542831) (lf 12953542831)) (node (lf 48934106505241) (lf 8486529212276024311894) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3260743) (lf 1122439) (lf 1122439)) (node (lf 10773096719422698307588) (lf 9150449835259330035736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 8265096208204882935862) (lf 127008023109831) (lf 127008023109831)) (node (lf 106993846205060452603936802) (lf 7305631303900850290696) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 9150449837458353291292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 8633977051981774651456) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 693631314334793740) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026205551489900678) (lf 819749699241558060) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11946721428) (lf 1008916274136809512) (lf 11946721428) (lf 11946721428)) (node (lf 14295916691) (lf 8634103157169387765832) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 999881586957287446) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 981902375571374166) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 8486403088396713525292) (lf 175926222913568) (lf 175926222913568)) (node (lf 12765696389844702937114) (lf 9150621011627589025888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162391) (lf 936839987864404006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900803497552822404) (lf 3424597) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 88858040197222780681601030) (lf 9150539907251877609496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528713) (lf 8412724203990356328502) (lf 4899528713) (lf 4899528713)) (node (lf 6778560549) (lf 6494019600652427411464) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 792710506137124876) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 1035927976698888203) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 1053958868151468072) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 8634085144969901506636) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147481) (lf 891797394520850458) (lf 8121147481) (lf 8121147481))) (node (node (lf 14966579351) (lf 1053968763756265483) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 1843405) (lf 84670650449946) (lf 1843405) (lf 1843405)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 936859785516154954) (lf 286725)) (node (lf 53328528777241) (lf 6346382606463792283672) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 8265123224305089069100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008926177527169180) (lf 87968782680096) (lf 1008926177527169180) (lf 1008926177527169180))) (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 9150566928849641881624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 9150611981338590085174) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909249589412) (lf 7305703361494888349704) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14161191059) (lf 83571943604235) (lf 14161191059) (lf 14161191059)) (node (lf 1450159) (lf 9150638988642703196188) (lf 1450159) (lf 1450159)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 1648378493358686254) (lf 7305793435686459179020) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101715094446217) (lf 963872583899070522) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 1035945568885194792) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 8634112166567665778764) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039992) (lf 6494001599448057430048) (lf 2039992) (lf 2039992)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 918817891967893528) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840344261) (lf 9150422830154240180278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321423) (lf 6272523563778688778248) (lf 15101321423) (lf 15101321423))) (node (node (lf 385041) (lf 3490145) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 1008892084880736284) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 8191291192222633558024) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537312403) (lf 1035911486239457304) (lf 10537312403) (lf 10537312403)) (node (lf 11215908654132681310224) (lf 1008906378532012072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750395977) (lf 8412634141893413404744) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040730801) (lf 720657310145576980) (lf 16040730801) (lf 16040730801))) (node (node (lf 120409073885339) (lf 963880280480464968) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104749883086422042) (lf 1117021358502264872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108003719927611542) (lf 8486529211176512684116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 7674593222366639472676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 7896026202248525037592) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 8486403093894271664182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401054597152) (lf 828744803935240200) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 8412535038512355262492) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173398221003) (lf 9150611983537613340730) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 6778593321) (lf 8781316788803793485836) (lf 6778593321) (lf 6778593321))) (node (node (lf 84023517546408279848181766) (lf 105562176487464) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 963875879145439272) (lf 12282388643) (lf 12282388643)) (node (lf 15101206673) (lf 9150548940839411433544) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 738672808166719510) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 1035940071326973963) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581215) (lf 7379562415175108132908) (lf 1581215) (lf 1581215)) (node (lf 66526426865737) (lf 8634085152666482901082) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 101166210547750) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541129293829) (lf 3342667) (lf 22541129293829) (lf 22541129293829)) (node (lf 15369347237) (lf 8265042148516679974936) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 8043744286519220420662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 828752500516749320) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 8265042150715703230492) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 7305631306099873546252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48929945346069) (lf 1008900883591462956) (lf 48929945346069) (lf 48929945346069)) (node (lf 1396180759362289686) (lf 954875276826345512) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14698569875) (lf 7896161338824648720460) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7305631313796454940698) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 1008926172358901850) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8043699245025388494892) (lf 106115288670369) (lf 106115288670369)) (node (lf 14698504347) (lf 9150639029324633423974) (lf 14698504347) (lf 14698504347)) (node (lf 3326231) (lf 999900283755282474) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 7674737355146901635140) (lf 548875)) (node (lf 87045020344130017658339344) (lf 7379400274593406222360) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 9150566939844758159404) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034719) (lf 12349038680) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 8634103130781108699160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 7379562422871689527354) (lf 5436416009) (lf 5436416009)) (node (lf 7986864231) (lf 909828288926007304) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013756563) (lf 702645113813434392) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 918828887084204072) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 8412724209487914467392) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 8191246158425383026700) (lf 16040943823) (lf 16040943823))) (node (node (lf 828750302635278484) (lf 900825487650652224) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 1035947767908483112) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038939215151174) (lf 8265105231896812109908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007725) (lf 765699903489130528) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 1008889885857480728) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840311429) (lf 7896071254737473241142) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070879) (lf 5682263782215928414216) (lf 14967070879) (lf 14967070879))) (node (node (lf 385031) (lf 3375461) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 1116978477548240924) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071983720075411622) (lf 5903624713299868942348) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108257235077) (lf 85770966990876) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 1116992771199516712) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 7896161336625625464904) (lf 114912858317001) (lf 114912858317001)) (node (lf 15973613744) (lf 882786896731209748) (lf 15973613744) (lf 15973613744))) (node (node (lf 837756402579759250) (lf 1026930672914726919) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816283967642) (lf 8043600165833586163756) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603593) (lf 9150639019429028773972) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 9150422813661565763608) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8043699250522946633782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101206689) (lf 828747002958528520) (lf 15101206689) (lf 15101206689))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 7379535384781250838556) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7527172407557188288576) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843396739112) (lf 6124994649384040972300) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 118207768879251) (lf 117656804573224) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416606373) (lf 1035933474257109032) (lf 12416606373) (lf 12416606373)) (node (lf 6107603027) (lf 8634058121173113978952) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 792716003695263766) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 963886877550231636) (lf 88521223397517) (lf 88521223397517)) (node (lf 1499311) (lf 9150449846254446313516) (lf 1499311) (lf 1499311)) (node (lf 53332287234073) (lf 9150612001129799385178) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 7674728331454972461094) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 9150485864056349065240) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8634040096878999814198) (lf 4899528773) (lf 4899528773)) (node (lf 15772442787) (lf 6494001586253917896712) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 9150485866255372320796) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027432133) (lf 9150503900445091135552) (lf 14027432133) (lf 14027432133)) (node (lf 129207784521898) (lf 7453232280287582666764) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 18143619751945) (lf 864791193073483830) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 1053954470104891432) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 8634031101774372962380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 828755800259641370) (lf 2023655) (lf 2023655))) (node (node (lf 10805829783) (lf 1117012563415990362) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8633995055385167888428) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 666609718919331852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 909835982286176326) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 8486204919017992585240) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042021381) (lf 8486529189186280128556) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913153249393756520478) (lf 114357464399952) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663433) (lf 9150638986443679940632) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 7527172404258653405242) (lf 114912455614601) (lf 114912455614601)) (node (lf 56631493189671) (lf 7305793433487435923464) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 46731190509587) (lf 837753102634795032) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 1008900880973791272) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 8634103152771341254720) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 828744804740546580) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 981890280943468608) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780440) (lf 1035951066443415592) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577847519) (lf 101165807894560) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 1116976278524985368) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412634141899923931268) (lf 8633941017687197483062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 7527046286976412385308) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121016421) (lf 6493920523659648335884) (lf 8121016421) (lf 8121016421))) (node (node (lf 14295408773) (lf 954848891969896476) (lf 14295408773) (lf 14295408773)) (node (lf 864788446912544912) (lf 981886979388424232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206735) (lf 8486457146985404858440) (lf 15101206735) (lf 15101206735)) (node (lf 1007735) (lf 936830092259754004) (lf 1007735) (lf 1007735))) (node (node (lf 981886983952621714) (lf 1117002666804314119) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362575917) (lf 9150404810258172526636) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 8486511197877514797142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 891802892078989348) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 8043645190834743672856) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 9150503894947532996662) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 7379562406379015110684) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 6051225687487578062860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6715326495144419672198) (lf 126452897726504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12349489316) (lf 954873077803057192) (lf 12349489316) (lf 12349489316)) (node (lf 14430150867) (lf 8634085142770878251080) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 7674737329858134196246) (lf 958565) (lf 958565))) (node (node (lf 10805813397) (lf 1035944471588290644) (lf 10805813397) (lf 10805813397)) (node (lf 175926223011888) (lf 8043681230626878980140) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909840411) (lf 8486529217773582450784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 891803991590617126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 684626317392527492) (lf 3342673) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 8265096191712208519192) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 8486484158687564480566) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778806341) (lf 7674593206973476683784) (lf 6778806341) (lf 6778806341))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 8412697168098940895260) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 8412670166292385923136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645))) (node (node (lf 88520954929301) (lf 981884783385329718) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669479) (lf 1008922871206674472) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308436063486509076) (lf 9150548943038434689100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577781943) (lf 7305793443383040573466) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 1035953267681312868) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 8265096202707324796972) (lf 13624713411) (lf 13624713411)) (node (lf 1794253) (lf 720657312494387220) (lf 1794253) (lf 1794253)) (node (lf 3391773) (lf 891809489148756016) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 819738698689347608) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111478853827) (lf 9150620983040286703660) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195735) (lf 5682227753418909384712) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 918828891648401540) (lf 3342687) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670245) (lf 900805692213231644) (lf 3288670245) (lf 3288670245)) (node (lf 936859236700815496) (lf 8265042167208377647162) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143526567) (lf 891787498916200456) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980732527781374738436) (lf 963853892201398296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605713) (lf 1116987273641295912) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 7822338331533634011208) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 693635712381304852) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590957988797898440714) (lf 1053947874981527616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104750433446281258) (lf 1053967664244621352) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 135804116066455) (lf 8412724220483030745172) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510730462) (lf 6272640672762163413028) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 8264916047727113371672) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 666607517547266056) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695889) (lf 3342697) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 9150359765465805717532) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121016361) (lf 7453151215494289850380) (lf 8121016361) (lf 8121016361))) (node (node (lf 47832447000599) (lf 1035913685262712860) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 1116994970222805032) (lf 1499315) (lf 1499315)) (node (lf 14027432081) (lf 8265105225299742343240) (lf 14027432081) (lf 14027432081)) (node (lf 811091) (lf 720658409657204758) (lf 811091) (lf 811091))) (node (node (lf 33537319477275) (lf 963882479503720524) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953542815) (lf 8412553061706957799468) (lf 12953542815) (lf 12953542815)) (node (lf 66526426882073) (lf 8634103164865969160278) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 7527172385566955733016) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 8412670160794827784246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023779) (lf 720650713075810312) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 7527172387765978988572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 9150485886046581620800) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288167125515646877738) (lf 6051252709085342334988) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7896026205551422750854) (lf 900814492534374444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349374612) (lf 1026930672914726952) (lf 12349374612) (lf 12349374612)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 6051252716781923729434) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 1008923973335646294) (lf 1302559) (lf 1302559)) (node (lf 1441187618913386528) (lf 8633977040986658373676) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765696388194831515674) (lf 9150639026026098540640) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 828759099868315690) (lf 3211543) (lf 3211543)))) (node (node (node (lf 900803498022609030) (lf 3473749) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 8265105198911463276568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 8486511180285328752694) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 828755799051681800) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 8043744292016778559552) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 882806691430170636) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 101715631349911) (lf 1053942377423388726) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282290327) (lf 1117009263874179112) (lf 12282290327) (lf 12282290327)) (node (lf 14295802005) (lf 9150593979034708475980) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264583256) (lf 999883785980543002) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1826975) (lf 1117019160485757030) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 8043744281021662281772) (lf 14161600707) (lf 14161600707)) (node (lf 1843357) (lf 738678308073668640) (lf 1843357) (lf 1843357)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 111063023157322) (lf 548869)) (node (lf 53330676293661) (lf 6715317487938654404632) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 87969185333280) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 8486511163792654336024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 8634112154473037873206) (lf 4899512329) (lf 4899512329)) (node (lf 125909249589412) (lf 792708307113869320) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10403111059) (lf 9060024331) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 819749693805658152) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8412697187890150195264) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 882782498684698636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715631349897) (lf 1026922978682372154) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639129) (lf 1117010363385823272) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007723) (lf 828753601639006240) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 954846689523728408) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321375) (lf 6493884492663606050824) (lf 15101321375) (lf 15101321375))) (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1026906483658653724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 8265060181606887161914) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805189808295) (lf 999873890375893000) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408787) (lf 1035911484024225803) (lf 14295408787) (lf 14295408787)) (node (lf 11215908654132547092496) (lf 1026920777309929512) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 101553310987325458780586000) (lf 8486421118188385828936) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1949904) (lf 6494001592850987663380) (lf 1949904) (lf 1949904))) (node (node (lf 102815008776339) (lf 981894678989979720) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824107) (lf 7379517379178834346028) (lf 12550824107) (lf 12550824107)) (node (lf 1108007568553853078) (lf 8634103163766457532500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3252619) (lf 747687704002871332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 8633895965198249279512) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8633977046484216512566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 7305586267904576503816) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695903) (lf 3506539) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 8633895967397272535068) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173263995074) (lf 8634112156672061128762) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8120770601) (lf 5682272791614206427148) (lf 8120770601) (lf 8120770601))) (node (node (lf 84023517546408279781031942) (lf 109960223064104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 981890277923356712) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 8265123239698251857992) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 6272640665065582018582) (lf 2023635) (lf 2023635))) (node (node (lf 10478020867438799962132) (lf 1053954472051294284) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1532087) (lf 8412580083304722071596) (lf 1532087) (lf 1532087)) (node (lf 48933972287513) (lf 9150593986731289870426) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 8412616101106624823320) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 7674584199774221926408) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 8412616103305648078876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 8412634137495366893632) (lf 14027432139) (lf 14027432139)) (node (lf 130857656139978) (lf 720652912099065868) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 18143619768329) (lf 1035922479140667403) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8043744303020015894674) (lf 8043735291414593568844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 720660608680460314) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 8265060173910305767468) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245066955) (lf 720650715424620552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 7453367404769078444074) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 891820484265033796) (lf 286739)) (node (lf 87046200935750735069642768) (lf 7526974227183351070744) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 8412724198492798189612) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690001951) (lf 107760394633284) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 9150611964845915668504) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286921) (lf 8412580091001303466042) (lf 5973286921) (lf 5973286921)) (node (lf 7449927751) (lf 936849886690279432) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161240211) (lf 83571943735320) (lf 14161240211) (lf 14161240211)) (node (lf 1433767) (lf 954857684640038952) (lf 1433767) (lf 1433767)) (node (lf 14027448519) (lf 8634085138372831739968) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 999876089399148556) (lf 16040943791) (lf 16040943791))) (node (node (lf 828746454143238280) (lf 918839886160166976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 1053962166686400552) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 8412679184486756958292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007677) (lf 792721501253402656) (lf 1007677) (lf 1007677)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 1026904284635398168) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182341) (lf 8043645207327418089526) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038159) (lf 5903624711100845686792) (lf 14967038159) (lf 14967038159))) (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 6862963500321660567580) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 7896161328929044070458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295441557) (lf 819740903148535836) (lf 14295441557) (lf 14295441557)) (node (lf 12953460909) (lf 864793387331960872) (lf 12953460909) (lf 12953460909)) (node (lf 14027448525) (lf 8043735289215570313288) (lf 14027448525) (lf 14027448525)) (node (lf 1704112) (lf 7674737328758622568468) (lf 1704112) (lf 1704112))) (node (node (lf 981871590655615122) (lf 1026930675263766600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362575931) (lf 8264961094718503436332) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882133) (lf 8265123247394833252438) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 792723700276658212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 7379562404179991855128) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 8412634131997808754742) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709957996704) (lf 7305604282303086018568) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 33538124898341) (lf 8264979100320919928860) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162635) (lf 7822320312737077985344) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 6272568601973985820684) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 119855827861544) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416606357) (lf 1053947873035026472) (lf 12416606357) (lf 12416606357)) (node (lf 6107619411) (lf 9150566955237920948296) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 101165136805910) (lf 1728691) (lf 1728691))) (node (node (lf 10805813403) (lf 981901276059746388) (lf 10805813403) (lf 10805813403)) (node (lf 1499295) (lf 7527172396562072010796) (lf 1499295) (lf 1499295)) (node (lf 66526963769369) (lf 8634112174264247173210) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 882796792335859750) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239321546787) (lf 9150503878454858579992) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 8634112179769926238370) (lf 828753600028393480) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027071633) (lf 3539321) (lf 14027071633) (lf 14027071633)) (node (lf 95119165653132) (lf 9150503880653881835548) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724033677) (lf 7896161332227578953792) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 747674509863337996) (lf 7315742821) (lf 7315742821))) (node (node (lf 48929945329673) (lf 900819990092513334) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639143) (lf 1117004865827602472) (lf 12416639143) (lf 12416639143)) (node (lf 12544308436063486623812) (lf 9150539935839179931724) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023639) (lf 7453250302382673575962) (lf 2023639) (lf 2023639))) (node (node (lf 1319071) (lf 1035951068658057312) (lf 1319071) (lf 1319071)) (node (lf 6644342851) (lf 9150503889449974857772) (lf 6644342851) (lf 6644342851)) (node (lf 999919527894007962) (lf 720652914045222924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 1071957878195994672) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 8781560015069509140550) (lf 1106053)) (node (lf 106113677910169) (lf 8633778871607937433624) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 8634103141776224976940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 122054045843544) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552966797) (lf 3211615) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670247) (lf 774704900767809564) (lf 3288670247) (lf 3288670247)) (node (lf 114912455598217) (lf 7822320309438543102010) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190542357) (lf 900803497418096664) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622125) (lf 1026915279751708712) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 9150611986836148224064) (lf 14966972619) (lf 14966972619)) (node (lf 1958095) (lf 675621313871790100) (lf 1958095) (lf 1958095))) (node (node (lf 50031738724379) (lf 1008911878707740736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1053965465221333032) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 8265123246295321624660) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023663) (lf 882793493800976416) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 7379472332187444281368) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412670170696942895236) (lf 9150449851752004452406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690018385) (lf 7231790284410349322248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 7822194192156302082076) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206375243971) (lf 9150548933142830039098) (lf 129206375243971) (lf 129206375243971)) (node (lf 6913040457) (lf 828743704692031500) (lf 6913040457) (lf 6913040457))) (node (node (lf 7822122132367603810436) (lf 963856091224653852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 1026922976333217832) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 8634031099575349706824) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 5903651740395191353366) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 1117002667811340360) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 7084387488397454164012) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348761) (lf 8634085150467459645526) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 936838888352776228) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 24741763391523) (lf 8265006119719660945432) (lf 24741763391523) (lf 24741763391523)) (node (lf 127008023060679) (lf 7896161326730020814902) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 6493974564656153624584) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3359091) (lf 5435957257) (lf 5435957257)) (node (lf 33538124849165) (lf 8412580074508629049372) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 8412616123096857378880) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261609034) (lf 6125012663782550487052) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7895918115861830975622) (lf 128651921014824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12349489300) (lf 963880277192015912) (lf 12349489300) (lf 12349489300)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 891795195497594902) (lf 958549) (lf 958549))) (node (node (lf 10805813389) (lf 1035944469373550603) (lf 10805813389) (lf 10805813389)) (node (lf 175926223011872) (lf 8265042159511796252716) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765696389844703002698) (lf 8634103170363527299168) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227925) (lf 909818390100131878) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7379382255801213173892) (lf 3375445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 8412670144302153367576) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 8634058111277509328950) (lf 5973286983) (lf 5973286983)) (node (lf 59930162520133) (lf 747672310840082440) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8486457142587358347328) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 765688908372852748) (lf 7315693613) (lf 7315693613))) (node (node (lf 84122774184073) (lf 1026920779659116598) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388647) (lf 1026937269984591912) (lf 12282388647) (lf 12282388647)) (node (lf 14295916741) (lf 8634058123372137234508) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 882790195266093082) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 1794205) (lf 81372115566612) (lf 1794205) (lf 1794205)) (node (lf 3440925) (lf 909823887658270768) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 837753097467265048) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 9150638997438796218412) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321435) (lf 5903588682303826657288) (lf 15101321435) (lf 15101321435))) (node (node (lf 918828892453732493) (lf 3375457) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2751766537) (lf 918820090991149084) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 8412616119798322495546) (lf 110514207752328) (lf 110514207752328)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182981046451145187332) (lf 981868290710913048) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 91880723694654925561987088) (lf 900819985864507432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040845519) (lf 7896125307828606435400) (lf 16040845519) (lf 16040845519)) (node (lf 16040943823) (lf 6051252713483388846100) (lf 16040943823) (lf 16040943823))) (node (node (lf 85232590957989897410068490) (lf 1116998269764829248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104750433446281242) (lf 1117018059967332392) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1108007568553951430) (lf 8486511196778003169364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 9150359763266782461976) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 8043681236124437119030) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 5903633718300100444168) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 7084369465202851627036) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314768067) (lf 9150593969139103825978) (lf 129207314768067) (lf 129207314768067)) (node (lf 6912811049) (lf 7674512144379207122956) (lf 6912811049) (lf 6912811049))) (node (node (lf 84022336846697872777953286) (lf 1035913683047514123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532083) (lf 900825483422728232) (lf 1532083) (lf 1532083)) (node (lf 15101206729) (lf 8412679177889687191624) (lf 15101206729) (lf 15101206729)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1008918475777507404) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581243) (lf 8486340038001930223660) (lf 1581243) (lf 1581243)) (node (lf 53332287332425) (lf 9150611998930776129622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7453277330577507614758) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 7822320290746845429784) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 8486457137089800208438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772459235) (lf 6125057697579801018376) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3506547) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 7822320292945868685340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386380) (lf 7822338327135587500096) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407411962059) (lf 6125039685380314759180) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1253401) (lf 918828891043889196) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 1035937872303685672) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 8634112164368642523208) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 6125039693076896153626) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 1035945571099918422) (lf 2214846491) (lf 2214846491)) (node (lf 12953526449) (lf 9150485875051465343020) (lf 12953526449) (lf 12953526449)) (node (lf 14967070931) (lf 8634112179761805312100) (lf 14967070931) (lf 14967070931)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 8412679151501408124952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 9150593966940080570422) (lf 5436416069) (lf 5436416069)) (node (lf 125909316706469) (lf 7305676339897124077576) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8634103132980131954716) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 1648378493627318318) (lf 909828289194442764) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 101715094462601) (lf 1116992772206690358) (lf 101715094462601) (lf 101715094462601)) (node (lf 16577388711) (lf 981902372551442472) (lf 16577388711) (lf 16577388711)) (node (lf 117112082825364) (lf 8486529206778466173004) (lf 117112082825364) (lf 117112082825364)) (node (lf 2040054) (lf 6125057710773940551712) (lf 2040054) (lf 2040054))) (node (node (lf 1318945) (lf 1117019159478976523) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8265105209906579554348) (lf 15235342531) (lf 15235342531)) (node (lf 1745101) (lf 792721503199559712) (lf 1745101) (lf 1745101)) (node (lf 3178785) (lf 107764488273988) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p36202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fe0f680caa2fb0904135517b88ae16923e6c05b008201e205ac7cd0169445e27c9116a2f3010482d517781e245d628780caa2e703c48b8c51101951f6646787d8a2df11d4294516d89562d628b5c8550f6545a63f58856a203440405a50e185f643828b3c0f122c5459642b886191e621828b1c3010195458602980b50f8e23c43d9806d000a43928afc3310195441e05a91070281457602f83030195456e338826a902f1edc40b514f81aa14048a7515989f2014c1f88475088d455e06a85070d26453a3e5c7cb0169455607282f08f971f2c3db806c8fa31f4405a515380a6059c0a050518c7641428a8c7b710dd453e150847b0f4f014c3d3514d88421a1a8a5c7c701694396872827c91b323e446c8742a293014c148803300d1451e3db8824a28b059c069829505ee203a885c053006a121c03550ed8c7614aa407c0532216226c407827b001e0014876510b80a61eec3f1910aa203440413f51438fbe1fb2879c015016a43cc3d1514181fe0d5a429c8e310a544fe07f912090bf210442f47c98f9202d2828c0b50a5641443e3513d860e1c9a89dd12f07b944e620f903ea23b447410650fd848243f289bc053019e023403587b70f8544d62a786090bb1435e02f90d6a26737242558d7e854f020c1535131876a0c641ee483791f220da887c0e305ce443a897c8e9108d44b612a835aa2570c0c14251298f26239c47c88f68efb1d4c2a685c90ef91eb63d6887ea1af0c0c86b508ba1161902445c8f91115210e3af8363052e0f5241ac8351206210a474c8eb11d11f3e3e780b490f323e443c512782520d5a661c6b5198544961ea87b18f6220d2891c5130195448602e81f906e20552409c8f11025447e11f86970501202e471880aa23b20043dbc8e30f6d445602b82952229446e0b3820ca233015405a9107028d445e06e80b49047240c41a4815902a208c190506f807e41ba88ac03100d11f0647987c0a1bb437419050378e861e4c81b88d6a21f011c04c510591e62052880d1051015201e02b910e8f57077c0dd80b5011e1f1c47887be8f43201c40787a10f561ecc42e910090b31f2c05a47a7816a1f1c3e587a10f4e1ecc42c9101a20201b2889c8e310b14446407889b10b9443e11f827ca21b0fc42c5844ca21701a4001813e86470c8c05a482391e6208a884c50d0195440e88180b48fbf238c3ef51078fbe441647187caa2071f34835813e86471f3c19188278f56209a880c007088d1f6e47887daa1ff015401980d302ce436e03480b521b61eca87ec30f00be0dbc14247ef919e1fba87dc36f06a943a68748806a1f3079409f50f791e2201a03ac05b00e91fae47987eaa1eb090c163485591e22152879c8f30f911ffe3d087ff041d43c605c8334a1df03fc0aa47e18fc2233c40650ed827e01a4875c7db21d323c43d947d591e61f52873c7ab101d230647c88c0a1cb203c05a87ab0f9d438e18582c2a1c308fc13d50df820e06d286ec0b51042436e47887c6a1b3017c18790d784820a1203dc05b00f5412e02f830f04820a1a419c04320951ebe3d78832a1ab092c12687508efb15c443f877d0f5b1eb447650d3840a1902421c84307ad43460a88382a19f065c0e350a5a14a20d2866c31507a9432e07782328b1b1d84221858c8ed70cf41ab43898ed60e243c050c9848a00aa3d8c7b11085431e32087570a96228c43d8570a18b090c023826aa18304a486050c3908620ae481882aa1830cfc1c88356a17f21e447c88a0a17b081c1eb50b9871a42e285dc33f217304bc1ab50b78ea61df285ac13d06c9236e46d8742a16714f439550b18fee21ee475887a9113222448187f2a15f04343a850ad9122229c41e50ab90ee42a64818888a14f2224852c90311c9428e0768334a143176484fc743111a23ac46d509d90ee220e4818882a137425c3a8509986660cac0655097804a009c337509584a20c3416050938eca16dc09e858ea1230c2c15f508f86120b02846c63f211723a447588a2a1131d5c2d6854b0add421e00c80270865421678382d51fe1420e1d69081848641fe18582c0a0fb16642c88110a0f7016c07480748b4f0fec2d350798a2a0fec2645077a0ee3a8c2398e9ca0ef122423b8e9aa0eb0c8440388f110411e0e3b38782a0e702f4063822ea0e3018422f877308b941be02d80e7030201da836c85b20d7233c3f05069867e0d52833c0c30055091612282470ea14196030851508b9418e28f80caa0c304142b3505f8e8a1d2c2d1505d83e218ca82dc0e700b6061c03a489591e2225282cc0ff026d08de05b80bf046508c611b80b90461415e0628232a0ab016c0748078a0a72154828c8f110d5413e091825d0055169e28a84c08b43169c3a385a0a08f0fd4823504d8a1e018424883f308bd412e02d80eb092e01e2824c05b0a1e125422f504789ca411628684c0a087143c24a845ca0831e4c1ea88f711f2211281fc26904c200aa81ec75f0b9e1df281dc78909561bc481cc5d70f26222481bc90311e940d612482bea0671e2437884ab0db522be47c88aea0631e4c40e88d511f940be3c484ab0bb940b6352901e8a6314c42a080caa0571d4c3ae85bd0ef940a608781aea04f1d2c3a386af0d520c4414250258ea61d7c3be50238ab2156c01550218f160ce41d7839ca03f0924184828ca03b1e24304854f0bad) (ReplayFast.packedGroup 6 0x48e62a685dca46f015c42e911321ce2164005827ca46b038406552338092026a8eac0ef23a948c61f8847b22d7111c8b5806c8447146c0f58591243e17a41118632a45f07c40779170a45b01542c588eb20da051a915c03501aa0a84243806ca45319943735227806a11bc2239225a2d601aa911c03d013505ee083817aa44307cc08381aca43f17a4814521d8d1e1c0290dc10d067e06b290cc26b06820d5a8dec3f30b3246f290bc2cb047a0aa290ac1ed07c608d288bc66d222d484e34d86a10ea148463378750a41f180c04e520d8ee21e72905c3ff07fa1d42904c85f0889481e874827ca40b447c21952038a1e117a900c8cb111a175a8ffc6390c3147f638b879ca3f70c1407683e3066947e611d914921d209ea8fbc33d06a947d628d8464a3e701740fc80caa3df07b48f751f183f605528f7c3e502fa08b28f6c71f0f3947ae0f780caa3d303a48d751e787be0f428f2c17f2242006403a51e38cbe1a028f0c1f9060a0f7c1b883d08dd71c2c37551af807e46ba8efc17f0ffd45fe02e917ea3bb132c04751db81da47663268546a3af174c0cf51d58c9608ca8e9c1fd07a1455e0cc91570fd947461de80caa39f0c140fe9172a0c707f483151cd826e040c1aa51cb8e1a032a8e4c0ff02b9471e0fc805d2311471688f8436a38709f40098446a3830d7c13f50638626418a8dfc65f0dd91f563ea811ca37b146c22e51bb8a1e11728dcc0e503b213c404d51b7805210d283ac8a70fa21ecc42f9074a36b0914135507580da001c222485185ee1a4483a827c8d9705043ed87d2883309f4404881110a2217c44e8419089216bc36551b38b16051a8d8c83f0e8546be0c28074833705048a1819aa33f467c1e851ad87e611928d5c23f21ee204c13d82ab06be46a61cb83d0a34f0e6c81b51a58f6e01b28bbd17702a9468e0208074a3430f443b7919f86261e72886c371221946761f58446a337143c23251998ede1e728cbc1f901fe05528cac84b0f25464e29f872ea3230c4c8c7c51d0195205629b872e85530bd440a82a8a30312543e6517782120d5a87cc31301951fa644388d68f8b1f6c87c420d81f6077c3e187bf0f8a1f7c3f48803027e0664106835f22df0e5c1e983d0a2af1f5c08d51538f5e1d0a8a7c0e509de02728a5c0ef045d45163c9884b07ad44de2fd8232a23f0fe41fb8750a22301a487590f8a21b44840ad8109075a44061e8831321ff1dbc311879c8303039c0c0803f00e943b60778546a1cb137443488f6a09f4444223490380ae4392480c05722011eae06887aa91ff03748b748fd810a453a47dc2f722ad1e8602c87a091f3078487f48f58256413a479c4fd21d923c602c911e91d7140c88648e380fe44da46dc06122ed23560f0915291a707848a2406d80a601b2034c05300d101be029806e80d7014c035407180a601c236dc7870db51b763c386dc8db31e1c36c46d78f0e1b5a2edc7890bb5175e3c485d68cfb1d5433e41998102066213dc05704f50aa604182a8833702040cd419f8102067a224c0590891111e02c8446811b01fc04644af810a12ba222c0590889113602c844c88970164225428180ae0a0213ec05704f909fe02b827e828f01540a3414180aa05020a1c0550285051602a8144827f015409f44b1810a12c2259c0850965023e03f808e8aeb1d5c2ba45738eae15ca2b8c7570ae10aae04182aa896b021425a439d8f160e722eec7890bb917663c485d8874b1e2c1d243a38f160e8a1d0c78b07410e7e3c5839e8adf1d5c2b7419d81020672468c17d2301232e47588da910b23ac442482f91d620ba458c8eb1161231647c88f4903323e440c47f591f21fd23d2c8e30f4922e647188b88faf238c3eb48a791e2452a3cfc8f10f3d213647888ca90972134425483f909a20fa40fc84d103d1ff642687fc8fcf21343f348a5914e2292448c8a71121221e453888690ff229c43f4869914e21a23fdc8a70ff522fe46a88c490cf235443348b391aa22ca3d4c9030f5122f648188be90832104469489d908222f244dc841113921d642088748cb7226c32d48cf9136234245dc89b1175226646788989007233c40147a391e61e8a428c8f310a1201647988048f2724043c948f791fe1e4a47ac8f70f25238647a879291bf23f43c948dd91f61e4a3a1c8e10e85235e46f8742915723743a147a991ae1d0a32dc8ab0cb500563d480148f4b1e9400a47a38f4600523cfc79f002943be02981df01aa05b414a8031037243ba8c6c30b0e160efc16350e180ae438287cc0fb00aa43e28c5c0df007a01d2895c05f225544d63c491348ed31da43c0504380c2410a816c05f20590a1602f8284851b017c146428980be0a22143c05f050d0a2e02f828a88bf018422f415580ba05520adc05d02b5057602e815c80ef016c03b407d80b601f20acc05d02b1055e02e815680f3016c03c446180c21182231c06108c51176030845ca27f05e489f506587f6419282ac04120a9407e02f901ea3130c4c89151879002083288ec05d03da05f40aa50efa23a01a20bac1ed00ba05d487751178cd600aa40ec8d51039445606a911482f701740f6817b02a941ee3b4877e84b70b2c12d446580c21192432c84110c91ffe020907a8fd323c43f447c781b2021488b863d0ffe1f1a8c2c0270871460e0fb9172a303017c0f6837302a9)) (q (ReplayFast.packedGroup 6 0x233c3e7530b9e3e06ec7575309a4822372485c7530b8223dc46e887f12154c1e25585d6a60b15342b84f5b8c123d6a85ac76521694c0e2a585b10ae142763b2813d0b62045c2c7909d0ae14c0632a82a509561b7297fc4ab1edd4bf637982a507461b6445f883aa5f722fc36c52f98e9a1aba918c50124614b7e3c583b125bd4bde3a6835a8cb71e2c96f40158cb60052979c75f25e54bd641b882ca5e70d9485b87af11dd4bc682a83e6a5df21fc47690249337266c46e52eda4d215ba975c1bf1dcd4ba637a9036a5cf157431485eea5cb0c241248286a5c70c0c96b52e196ee2d942068b54a5bf1bcc15288e110460e72127c24f04a21d4296ec75104a20eb296dc88b1142190296cc08305ea1f3a96bc241050d4b5628083f1089a459425a52d381da0f9419a52d18a0a0fc434b844ca59f1a5c22552cd81f6441a965c4c30bea1322964c0850a06229a752c6390c7a3a92963c6370c314b160fa83ab03594b0e07691eaa58303b40f880caa57f3ffc2409008a57b147423152b986024ae295dc2c922b54ae617092b784860afa95ac0272516408c09b51a381ce468a959c04100ed4ac61da83d6a547017495152af8caa19f24e0d2af1342103c4e052af8822102c4d752ad8caa2702894d025076a44a2955d22508894aa6760816b1d514a9e0f792a5846a17f411652a380c21682950c51d0f390da607780e11d7d0d861b0873906d1485e36a9216a53f11d4225529d8d4a0a3294dc3050669477645288f6819f033c01791d50c96151c0db91dca533035c27c9106a52f0c2c06552958dd241e2949c30f05090ea608683a9252318a40da514381ee03ec755510780aa441a0ccc1e50332450c0a04817902e0a9a947c23f054d4a36027802aa517199c944c7750ea14a1e196809505d94a16284868f088d4a0e06480bd050e006c03c528183e6041c0ae527f8a36118a938c51524e149f60fa83ab06160f4293dc3ab212149e6071809ca18f16ac86352778a9616ac2b852758ca61ea2939c101035949c61fd845e887722c446144318862007421d526f81ca0272936c3f5086549ae3a68686a4d321fc47b526787221e02930c38d0f0149463779250a4bb09941ad5255867e0d6a927c38d06b949160a887770b51490e213915f8aaa15fa897c8df117e1b724ffc74b0d061a0402783f708650d6619e835893f70ad41d649f18cbe1b9a3fdc7fb11ed27a6450863e93c31ddc0a885a293af198c01549c590fe23b485b499b90f615c24b3c8a1114621e4485c8e90ae21cdc85b43a58cc6198401543a1874227c41d285f113d10e961d2888f117e0e844f8890b13f6259a485c3a113e2242c4b3c5fb138924fe194915e9217275c1d089f10c4a189c1d2888f103a242c03f80830bfa191c49f872b062a42644cd83b7060a032c19889670df20b6a4ebc3a5111e22fc44683a113e217ec2fc89c513ae15344fd879d0e8a1dbc3b389e113fe16bc92249fb81061bec385903313f50e961d083a513e127de3ae90b7131344bc1eb492782660d6a1d2c081010a17c42fc925c87430e9492a883d1122498449f879100fe1fec04081c9040a249c0ff92431336493c4fb83bf13120e844b39263865e0e341f352618102021430085f724b9495692789f7074a1e44040808324aa24fc30189c50de21be44fd89670cbe1c2c37482b524c149764f4923913ad49561d292551336490c3fd8849040e1e441eb5255874a1e4492e524f874a1e4404080850dea27142fa86030bfe27a449f89d72472224c3fe883f248649744cd497b90461fca1d0c3a50f2225ec040808501061be437989c513f6197c38586e707421e722efc2b50dd10e8630384b9074227a441e88910bb50e9692a8081010a020c2ef88c9118e20fc434889124c627a42ee92390e82275c300893f074a0edc9275263810a01fc2fb85f5127e27141db83b909be266c4b392578a461b6e197872e8bbf495492b89fb12f6020404280830db61b7492886fb0ca21cfc4fb879d0c0e177c4f485db112620fc1d28989077e266c1da896704ca1a0a2efc081010a020c2fb85df0bc6178449f87511ede0ecc1d38988a4ab495c4fd878701020214041925524ce1e4c47b88e10ffa224445e86dd0e7a177492e89e9133617dc93152678102021404187570e621ccc4eb86dd0be6231c4f488910bb949963c98735216d498e921893ea4bb020404183a124b949861d08988a4af0204042807f24ae24fc30085f70c06275c4f489c524721c2c447886709be148c3935257a4ae266c0408085076e490c3fc87f30ffa219c854926113d21e242ee87330f254986042807f0bea271426f852324bf1c2c3935257a4ae49761df8988a4b7219c44752578102021403f925707620ecc4b3893f0c0217dc30189d713d2271491c888f10ce137c291870b24b30cbc39552578f16020404183a124ab0204042883d107e22443c987570e66275c2ee85f313d1494e12182c0a4a30214041923aa49f26241df899aa487020403f924c92f71dbc4f0876713fe16d43b8897b0102021403f92431336409447387f5111640744f485f7127e49361db924b840e0722924d135248f4904446524590f615bc20384110d0227da921c76f13c21d9c4ff85b50ee225ec3ac808101060efc4c48339074a20e4920c8e9216d48fe288923d8a8a032a91dc6550db9) (q (ReplayFast.packedGroup 6 0x3f52772d3a50c0e4a8c4c985f10bf617e42fe84670046005c21989f5003e38ec09b8391070e38e41a9805f00b6152c2b8887f11da3a944e5895908163a647e782911f613a963ae90b69c7327344ed89e312e626f42a69025081638de3d6856e93eb007c00b89f5026e0e449e389cd0b8a278a4fac06100b627d471c84851e5527d623c846b1c6d264e4a693a50c0e4a8c23380c3016e017402d854709da17fc30189931c764e2c4fa818b072608da71dc06100b638f4798846f1e59264e233894d018602dc2a3937d2736139c27886030bfe13b42658523274a181c951805d00b64f349d6815f07220e344fa8e3b1326162c724846f1ea5264e4ee89cd126e278c4c98967040e19124fac46713ea4f1c4e64e3b80c2017c02e805b00a23a747ab8fd51f323c2c80a8f7b03d2034c28180fb1dc925369d28607254601848008e3b27824f344a68ea5271e3d6480c8f990c763ed27acc46700c201744fa8485091640347aa857d0b0a27324a6c60727824f34951846700b625344fa847908e2160c23589cd0afa3a5a4a6c6072546017c02e93bb08ea3f6c7ac83530b163edc148894ca79b02fc05b81d5030608ba9e0c01f002e193c2fe85f9030604da804c48f1ead2426283805103d2162c4848f3581aa0a5417b88a7220e1ecc00180689e5f11dc2418e949c77018471d8f2f08f211d479a4e3b80c2016c71d8e38a00301849e0900108f211d48045001a006122c80053cb890e123c80753c988f6018402d9076a777181c951805d00b639747518e490c76162c4ee4ea58c0e4a8c030805d00b6396c74e8ea51c8e16144ee53a5a77611ec9d253c5847e240a9d2d3bb274a01849d453a5a74a4eec32393c4900f0bec40351f9852247e29e3c5b90b5a27629e2c061091e406a9ddc06100b64eec83b53c38bf610ca9e0c06100b63a2c74884711d1d4eee9d2864727754efe9d38e9ca77b0a3c9b453bb80c2016c75384771d3d4ee6011801709da15f421953b3938226ec20689d2a75f11b474453a788da3a629d2d3a5268227cc9bc86bb13dd3ed61a993a71f694e3e030805f1faa4e3c7e94fb59f6a122c7d953a9891a123c80c4f2f891a3cba9d3c29112a13b960dd8ee49c7738f42388e3aa74b016c31a93a7274a38f49d28635274e018402d93a91d394e969a093a4a7534d049d493af27654ede4678704a75f4ebc9d3805b06a639a29d9c05b274e3a429d7d3a72682095423b93b305264ebc4ac86c112a64ed632e8682a767017c02d8e76a75f1a4c9d753b18e961d142d253af852625529d6c01f002e180c09b53ab9282081c4cf47ab81021eaa9d4c5cb0b7e17344ec812f12554e263b99388a74f3d9423380c3016e018423d848f090e403c80c86b189da151a356c6b10e8a1ab29d2c5cb0b7e16cc4ec8e2d13c54e76247847b20053d96246939c9dcb01fc017808f0f861efc3db87df114e01a4138813e9db33b647b281bf1dc93b660e181b91db14e8e0b693a182ce3c5a9cfc4b90dcd4e762929341273a172c2df89cb0bfe27629cec47300b6018474e53798eda4de2966c1e525994e6e05f801f0c0606ba716c76f2711387e70e8e2f1c3606ec7164e1d9c3a387c0df8e4a9c3b070c0dc8e1ca733018402d84731d1545ae009800522d54e5e19783e6a70f4e1c4a55395a2921ecc13c88a6a727152c2b75391871e1e0a913c3eb244d4e3e030805f00b611c42458e7293eb27d42d585bf134927d64d485ad13b925de4bb827513e94e3614782911d0d4e2e9c5938d13ba17344d2538d8b6e16ec4d4538b9242245c2d9891ca713018402e85550b494e1e4ea827512e14e1674881691c894e0e0b08e44a7034e040b3816d1e294e0679181631e754dfe14087e1028d4df606180b70bea151a9bdc6ef206d4de6030805f0e221ac29bbc06100be11ec14c8fd2a6eb4dd472a82971cad4dd614c82a11f094dce17083349c6738cc14c8f269f4b246c4e882091321399e7d282991ccd3eb614a82911f594dc6132926b06a9499e02f805d067a0e0a3f4c76724cd16363b087e90b194dbe00d8284a6db1ee442d8475088a001c035536b8dc61b94354536985ee240a3d0c7a104f94d9e86183d6a6cb08ec9b1c2ff04f946968d2886ea6c300f406f8076a6bf00740118029204615fa431c85310c54d7628e845ea6b70fd426053598bd206d2948c3bf25214d5e86a8284a6ab17540cf53538abe100e2018750a6a317ac2d3534f821616540ae419b83ca03ec0dc816103354d3606f8078a6970f5c2b8887b108d4d2628c86df0806130a9a3c8df117e1b5a9a2c8bf111d42863c48339032e42829a1c5d911120722994c08b07724ca29a0c7670efd4cfe388933d8eda1e7299dc55526731ddc3a8519b893e466c2515337807e01ea99ac3870ed54cce0f792968ad71cf42b5867ca65b0ee499653318cba1a02997c869116949b63418681009e49b2996c6f901164cae46f886709c510ae1a1812706b5107e20f842b00554ca60e590b10ae5461600c91849f8f01240504fb99f723f0c36a8fc6a64f109c24f5207a40e01b2992c7530b964c22991c11726054c863b18657206d4c7e341874d06a94c063789300a63b194c3aa9036a6371d3c1ab5319a3ba190246bc8d710fe15ba98bc87f11ad4c56208856ea627181c2f7531192ce19028bdc77322f54c3e282930d8e0a) (ReplayFast.packedGroup 6 0xc2481a50018d2e1e827fcc73d0bb93fce3d6902a9fd309041424fdfa48e40727dbc30305150dae1b582889f6b0f941194fb384820a227bdc65f0d053de63a0856e9eeb1d3c1c14f6787c24a9a7b2c3e512993d5e1f584489eab056c8e481929ea3039404f47a1a2d61e82786c76f0aba18a42cf4f0b88224aba047c08f25d63d9a784c0f101da193a76cced920ed3b6e1d682e121053b6623d93a89da710442078b529d4f36ac2088d869d3f043c9ac4e8f891618f42954e8b81be488a744c24304d53a163a8911f1cff19a40154e5b87e646ea728c6e32595393e124908e9c8f07d41d5830b06e2041c0ae83d1036a1574948876f0b3d00ee01d847f0cf6105a715d20d07a138a6083912093bb19ac25b86e6929b03b49524921924233cc2d78d10924316ac2da8cfa902f0ad417547dd810203ec0f290f28fab16c42db85bd1b451f0e3e189d10b6a27323e1c5c10b5e27723e0c9210b824d0449547bf8d2e4d8a028c0b7002e483c04c40318062014423d805d00b611dc72447b5867a0d6a0e6c1cd01351b2e2a6856e8c9721e445086448adb08ec9de44e9a3ba1912220c5eb035d10fe0f080d9220d0e4e1af927c84ef2104382420d919a1c12068c5670ea1023e0e181b91db501fe426870480a308340288477006101464a680f70062044c233805d00b609dc0688e5d0316078402884fb088210fc2808ea3124a24740a08ea127121f74723891b0f823a6420580391232023c2748e2a80a309dc02d894d02260174068818b1cba017c73b803108ce030c05b8051072611b474c8e470d963a8471583f100fe070c265890d0bfa151a1c9c05b129a044c02e818b0062119c75184691eca3a647ab892081a300c49e4827701a200c44a684670c960e4c1c6856c872700c405b894d04ee192c23380c30726151a358c8a51091192e07b80bf016e016c00f80170c6a192c9518ea703d2141c2c580cf123a1f9410f889b126e184c2e981af1ca206fc2ea8e2b1d4213a404d427780b600c413b93a68adb030c05f80b71d12151a13bc03108ce253402d81611cba4f2432680c3016e1ac2068c05b041a03449cc8e8e81a300c402d80d1041a4eba068c4ed0ad901fe01b807f01ee078404780d10f861efc3ef87a5114e09dc09f456d88ce030c05b856c8d97030c05b84ef0adb3d5c2a3420d88f600c2067c1e9011b162c0a04031811a01849ce8031011a01842b680cf091e3fd2067c6cb0062253404680cf00c2119c06180b7041a47649d440cf8faa119c03093a91c52391c247816301aa030c05f80b700c2017c0288fd5202a0bdc88a83e10f661ed43e080cf102e406a723c023002e139482385f3086538a62478f0a902f07a496447d580c2017480447a387c249541e846cb811a01849e5456d80c2119c061856d23b64ea22b6c3e5072702fc05b8603226d08369d484ef279500c6046803100c2123c7cc40318d9615b41c9820d011a253402e80611eaa03dc0b680d30062119c01180170c06121c9bb900d00d210cc3da85690fa915b61c9808d129a05b4089805d00b615b21c9c20d011a25340b680d3017e02dc030805f003e005c0db81c303721b2c7e98f091ef202640d682c9072e0e4c88782e31f663fa48a4823b05f6205a1c9c01f017e06b41cb806100be3f4c7f98393222a1ecc40992c5251e3fa2365c48d01190e4e030801f05ee0bec9628fde841b02344a6816d01a600c423380c3017e02dc030801f0726151c26586cb0c0617d427681af1db2121c06080bf00c201747828f511eea083404746cb818602dc23384f10a8d0e4e046894d02da044c02e805b0bfa0e4c2b6c18b12190e4e4a6808d0726070c0b6811300ba0184769805b0c8e3c340c58f0b254615b21c9c1b7072515b62c2891c872702dc00b85fb01350236030805b129a3a2c74f808d1d39023e0e1808e823b020c11f87a2811f0344047408d80b6018423380bf016e008c00b808d0ad216fc2b685c51d2a10cc08e86cb0bf608cc117839313e51b2e02d806100ba391c0b28113017e007c0c586cb123a248472785a10c3a06ba3e9d2a313c50476233808d0ad2008c00b806100b615b474a86030865023602d806100ba391c0b28fb5011a38a405b8017023a026c030805b09e213cc74d847d1d291b2e02d806100ba391c0b281131cb6062c0dc890c823b016c030805d1c8e05940468e290226075c0c586011235023602d806100ba391c07b808d1c9e07943658f7a811b00dc02d806100ba391c07b80c1017e007c0d781b5036e04743e987d70fb61f0c0a080a303c20eac0468e5b1cfe0b2416692d31d093ed6030805d0be627342d0861d268227442e589d89d3f016c0308e9f1d36122474e4f7b806e06fc08e4f578046005c2fc93c29d3f3d5c02d806100ba391c74e85850c8e3a7a7abc05b00c23d5c74e4f598e361aca7abc5b30b723cc69a089f29e57018402f87730d5d3b9623393b29d13180c1174e39854a40824fac06100ba1d2c3a285a893271d3c3a485a8929b119c06180b70046005c4a6899313ea38e42768e3b886617e42a34e3980c2016c71c8e8b090a3fe271cc47908d63a224fac993129a119c030805b1e523a4480193b908de3ffa4c9d3a50c0e4a8c233806100be008c00f8017132617c42fd85fd0bf210cc4fa8e3b026e0e441c38e391dca4cfc9c389d50886)))) (q (q (ReplayFast.packedGroup 6 0x50741a4834b083d213e38b85330e4d1e7e3cf884f082d52c632e8684a95f115c9f354ad8eba4eb2a55c6070f39219e2a684ab0b7e102c2928866a95315345d38bb30816149425588678ade1374433887ca94f1d7c4e254a58c0e4cfa4e2c9c50d95528e292908da11a42da6b6cd6d0df21bc45fc4d6d9ada1bcc5f054a18a9a1762a4fc4ab271d52762a6902ea937006c0148432a92f21e446287890e761e1ca4b856e9b8b1e243c38dc4a91b52348418682a5131974944545da8ba1bc43798be49af735ec37886f317cd35ee6bd86f91821524ea4986bb0d7a2d52a4cc6630cc251daa4bcd7708163532a48d491290552562e085c50b922992a49cd350d8e2de26ccc7890f0e366262fc75f0eb6317aa48c5c30b8e355aa47cc7f0b7e3122a46c74d0cc641faa44d48919e5522e18c83d4a913172c667548598b617146205483951229b42df8a7aa747152c97649178062245a947d485251e4e8ca415485a9165224a42548b9b1a368c2dc8d30a91316bc2e28d3ca90f117435654859aae16b46dc54839b2a16cc69c49e9a26a18244f454818ea64c22a3fca3f0b6e300aa3eca850b6e36c2a3dc5cf0b6a172c53054798aaa4f82a3bd4710056068c83f5475a8ea16f42e88d3ca8eb29942dc8a7ca8e702f4319547186920d2c0155299810a4a62a37d0b70ebe1d746165215a0f2131490a85a8a8db1e243c38dd2a8d71e243c38c76a4cb23bc932546986020b02a33c75d0ebe319aa32c8e1215240baa31c3f50985518630489e92039507e2e6941ea8bf517c37886f317dd517e60f86f91b11517660586f91aed516e5e586f919d55076340941d0d11516628e845ca8af211c1ea54278f12509aa2ac75b0ebe321aa29c88d110a424aa28c3f5098d513e442888ca89b0c645cb4abb95fe1bdc55d4ec9827a3b22a25c6690ea141fe83f83aca893031c0d75447a11642da590c6c316415116045924aa8871dcc3a85441a67e354aa1fc6ef0de62ae2742c7751d0950f618c9040a8774104a1cc3150e593f7e2da8fdea86f1bdc46254358a9a50ce2a58db0a86310449c7542f850a1acaa00d401098950b633a903691274e2c449542b8dea10449765429832a0a8c1d654278a9a4bb2a12c3b511ed508e3618b48a843007403a523b854648ea9f7c8bb10b9231e9f788b485af104446188c7116221a478582d709c14c96379932493af1a24341842d13ad44f689e872ea83f0824274541d8e9a420aa0dc84b226117b62f68750a5db1d5c97654198d862aaa3f3c55d13c105ce09e88810fce05caa0bc53b0e4d505629b8726a8271d9c3ce532f89c24cbc33e5411a802130aa07c0470141503620886f10eae23dc46e921f10d222c427082d11e15100e20084029b6716bc2e08db2a8071bbca015401819202f4a00540b8a7e1c9aa04c08b05b9501e4588f0aa80b0c54291872e9b03360437b86f517d9360660b86f91b01500e37986f117d1500619a9386a7ff40c416e53fd811623dc43484e0a7f7011c04d53f9840e45129fbc31505d54fd63fe884b040e0edc1d6819524960f64043831505d94fce37886ef1b054fc6072809aa7df21fc2ba464b8c9615d27bccf7906c54e1e2869386a7db42dc47388af10f215ac2b753eb9b1217046bd53a58de24e92934d2690ae94fa66ec85ab1b7d4f9e3b986a8a7cb0fec28a84c2a7c7126402184a0a68f1e1c32a86ef268d4f863b78750a78302ec05e93c0a7bf1b1c35d8b9aa7bb182498c53db916243ca9ecc5cb0b9e299a9ebc031136d4f5685683a2a42b031c0aa46b18eba48521eec6b107b927a644589e8a7a703ac03c53d1917e48ea29cc53901954f3e2af802aa27744ec85b523b8dde48ea9e6c19524714f2e10980caa79324fc39553c790fe22d27fccff90e621ccc36e93450bb93fe6470912f21523fe29e1c76d0d654f06163802909914ef62e085c51aa94eee3a587450b3d4ee62038680a76707cc08381aea75f101c34353ad8b5e4c229d4c5c120494e9e9a984c883971fec0e553a58cae44ba916c5c324594e8e2da85cb1a594e768308750a73700ac1a593998ac21d429c7c54d247242ac2b7538b90960f5295fd2bf1d21227e854889ea713045c3be53878a321caa9bec5c10ae93d567aa8190a6ef46541ec536d8cae46c29b1c8cb11861b729acc207131326248125355885a099c343534d8a6e109424e52fd83d6032a897c787225d4bae10384e8a59f16fc2e08d5c8fa717042d587d2a58f0c3439652c3806224c2957c03113454a9e3aa921e838f081c0e3529d84920c241635291817602e4163802503594a3e2df85c10b563512916c5bf0b562982911c5b514e1487e3c386ef0caa44ba90ec8e90fed48562da9308a41f05c49d14e8f81ae3a3a728c5191ca1483606b936ca3df0ec497e51dd81ba0c928edc4fd258d0ea60fe83a8a3b307a491651d58a124872428c29710a123fe27f88fe9f6b03b47da4f0b8dde3c2a867c3b3219d46e60769214823b015c08e516b88f64f2a89bc1e726a9445628492cea13b0c1496148f38a9642720ccc0fb033123c606d88f291d70bf447848e380b223aa017c02f11c50dae125836a888307dc22050f38dde4aba84ac311253907c60f891d4a11f03b48f7503d8ea640f274fc1f71d3d41de0949334a06b00f49a6502b83ee487a80dc045237140563709094a013) (ReplayFast.packedGroup 6 0x366419f89e90eb24c2458983b5175531662e79222962742dc89488ed114a2c4a539cd8b17e629cc62c87d522512db653d8d951b362fec10487d516d9294667d8cef19e22944615854f0c1240f4849888311c92f8e2e087550ebe242c089835b04aa4fb420891950f12224c8948be2a32b2f946bb878722513e9619f89e921061d641ad8113121525a66858d1b12d233b2632cc65175a0ed4a564c2f8eca04f47d24c2d985e224c6164bfd876a4654958490b8b8242dc473887924ee15c439d854d17fa242a808cc5918ae31848088baa9f4b18247d241a5a68206941e3833f210641a41ad938f82520e52997d3c71e15496e208925a9f4b3e942ec525b881e348a26ed25b09b949263c3924885a70b4c997521f91c212ac85485dd2852487a682cc0517ce2fd45ff8a3d0b622d92672cd0516ca339297dcbf5076a33ca6c0c6031b014b763b288caa5b7104436552498956503291dc5b725b64072896c113225925a64b48b64a31f170c5b251398caa1b62860d2dd20fd372e3c487871b95429e46f865525f5404689a889112c93e96a27858e88a718bc22985a08a73145c319452d8a5a14e26ffd2391adb4d1436b4d6780c2463a69ec0290acd30c6a5d94a0975f501c46e4b97822615d25b6c609076a4c625b2c4ab08221b2c9c7887d032a22fc91d83ac969f447c21a4b4188224e8a58dd4031b012c4e51c8bf104122a36304864094a7153c5294a57973a507454649e9a0fe0eb401289e894a71824a29913493d7482c23249e98052159c12749e58f0e1d5c2088f0b116a22cc43f88df0ade152c5fe49bf8816404c80884d11e0d26761889356932f150c0654995a98634b42db8a5e931b531469e85b114c91cd62fb873492d3170c2d58a5292cb1e1c37994248e6b180c39a49638b9a34e24a7d0a72269224e3ae92488fa7031c2a347358c020efc39a8dc51af61f4c6d08c111a1e53345cb47d38c020efc39a8d7b1b8a1f4c4e88bf519e62dd44a783b50632224c6d147d38c020cfca4681d106b60efc39a8d7b1b8a068ca5f87570fa630144f28d05293240fc4a783b51b8e52b4a688dae8fa70cfca4681d106b6068c0ca93410fa625945f38c1312b6171489c8bd692b7527444688e9204a0f1c5d747d38eae35ec19f94bf0fa635f44df8ce5293240fc1da94ad29a235c23e9c757067e52fca4e888d112223a447b83b51a22265ca4c8a57204a0f1c61847358c021f4c39a8d991ada33e45fc8b7b12c60ed418c8dad11271d4c82047358fa618043ab889328ba27ac6058d09129e256c1da8dd30e6a170485b88e72272525a449c7570fa618043c4889312d226343c886f928b6517c5b693eb06320f1c629875f131f4904a2b4969983e25a458d91390d8e2f724c6c6010fa61d5c3c48893131a346c5a7899d22721b1c66d498d8f121d5ca2a8957876a50f45d24893a182253c4b489571252271c4ce86f928391f4e30087870fa635b44b18893139e44e46b348938f0e258c449860112c22c3c5fd91390d8e2f42449c78712c618046b688931ade337c5b2896d8ea60ed4a1e48938f0e258c3008d6d067e52340ca84df19f6264444991392911224e19f94bf13225264a4681952272333c4ff852527c227a467744df89561e1c1da8ff909be1d4c3998b7d205e0c6444944df876a231447088f7208221148548869059a4ac42ed863b09bd258e3008d6d067e52340e790c1129e02dc060894b123625847d28991066a0c646ff941c8fa718043e986f10de6257c4a7898f28bd253e3b3898c8fa71d5c3c386010fa6253c4b6860112b630344b18b1322721b1c5ea496d8c021e1c3ab87d3129e26545a38d0b22721b1c669495b92b616fc2e08d4f13da44e24adc3b50eae256c4f683c7225225d24adc757118a239c19f948d03a20d6c0d194bf293240fc89c868113fe101c88f93e125da1d642a590b71b61253e3b390c1131a247c4b1894f283a26523e9c787067e52340ca895b268225b43e98bef131f257c58691390d8e2f3a4b6cced131e2d0489c86c719991f4e1da875711c242a4a508607067e52fc4b685bf0b821f4c89c8d2a931b0cfca4681a3227252f24b6c75711c2509c8548407294244d43408607293227d44de495b867e52340ca896d067e52340ca9341293a2234474898d227225ac1e393a912b52636a4e888d11d2219c5ef85c1204a0f1ca54496d8f0e1d5ca4e889111ee2234474886709560cfca5f9341076a263489c83c712da4ea44cf498d931a3374a4c85c127724e3a52bc9970b9216bc52b8cff02524f842b0835b299f157c81f54558f1217043a9833f297e0ed489488f711ba0f1c4be887f248252643ae9455299e31b2454c8a929ab212c1ed54d3911640baa68c55f27c1533618c94cca99f1dcc3a885490ac2157c2b8903f02260d6aa66c757076a4102a65c38d224d50761da82092837506c3c95139867e52fca4c941d0d0244e434154c98a2e131289cc1a32271507e2af8750a79b12949e64d679b3633c46978d6717e61d4c2e583b52252507c83b8c58a98f42a42ec54c58b5a171c53e54c38b66173453854c1a1525272a5fc13104d20d6aa5ec1d113fe0d6c3a88661207d2ff667e83b517f952ee446887b0d9552e62a786092125507e6978a730a4a507aa5bc2410d5d52d62da9128a113102c84454b38a46181c31f541da91a)) (q (ReplayFast.packedGroup 6 0x40ba4abc407093d242e2da8d8e8d631d4c35848c7a9924852458d09907cd224e3c394648f571dcc3a8873b8cce39fa39ac5c91459154e0278435005209aa271c5b50b822fc20ccc6010331137e2da8892895b153c617436182be0e5218bc819108909b620888c71e15069637b86ef183d06660cc81a504da0efc39a8b930e6a303c6eb87870de625b4686426d877e06940cc873504da0c5c1b04415a94a175a1b0c735078e0cfc60b85c1176240944738879111617dc603854d0ae2044c1ad9083032a40bc3018be8862f069439a819904da17043a98735062e34546c085f71b9644a4641907714ad0c5e2e08735062e0f1c3a987870de62594448887f22520cfc2fb8c730a9a15c4089835b21060654a4e8603189d0c5e39a83c7067e1704619875f0bee341c920888d062e420c0ca949d0c06339a18bc33f06b6044c094877d14b109b65fb8da70de61d4c67a83b50f0e50f45bb41a583324d0439a8da9077e1cd49a08c191bc61bcc3c387571a2e0ed48208319173d06661df826d033206943618b14834b069413681990dee17dc6e2875528460ed418b944d20810c5e1da86f70eaa180ca1e8b8924922d9a0d2c3bf03324bec26f826d034a17dc6e28cf307920f2c4e887550d6a367c99f87110d8218bca1d89971a6109b60cc93411b4617dc9a083bf0c06242a0ccc1a504da066216bc711267e1ca48e7872684db0efc13642cfa1525282136c2cf0b8217dc1e382d704da302c5d990250c06239c5f6887925b509b61e385c1067e1dbc35a826d16ca180c5d48beb0ebe1c4499f924106c2181c4468195294109b636086b50bee2eb46048bd50ebe4094301871108ae239c4728be50d5a21e4415841104da3de216bc3c70b8217dc3aa86f705ae0c5c1da84150f12509c89484110c06314a20ac6f70eaa31dc81291290c06239c39d8d7710f24c5218bc5c11a1230d4301875f19d610444e242d78dee0f1c2e0833f0bee1d543c382d7076a2594894887f11221ad418b84150a9a15c4089835b210606542ec86070c064cfc62844158c06313218bc411110a44b42ba42d7878e170419f85f70ede1ad43618b4716ca0b5c18b8361032a180c99f8c290c0e1d7c92394a086c30cfc86083ad0e96393c35543178c0633a216bc33f0bee2d1c5b286030e2233a2167c33f0bee4d041678c1f181a180c5f78411231e28fc094835b04aa420c8798195298222b2169c62f0f390b3e9a086f70bee51b43aa82cf12ae346a167c6f70bee51b419f876f0eaa195416783b512ca231446e88e111be21a44488845116222f440e904125620b5c18a8317041244bc89c86fb0a0a180c396879d0a46181c16982550cf60b541ad84e3025229ba169c6f7110a43cc16e82d3139210543d594a085af1d5437b83b520820c6416588850c062dba169c6031af10b3e32a86f71a16180c67684ab0822492416b86dd059e0b4a19dc6c3164506661df895b034a0f1c0cc86c3161d0c7606e82f921b906662fb8d9909be1d5418e819919f20ed4820831916f50c7661583b520820c6459141998eaa17dc26f8d99067e25a43b78581072e1d7c4c888c511ee2384416884511ce224445e903d24a24c240cc86c30a921d042a98b4321820d941b183d52562065417b8639087e12b42ed41998caa1d7c3aa90370676238445e9251118a239c81e88f71122211441681b726121ad43618b4307aa4ac418e82010c7217642eb8199095a4da41b04991876a26441e483cb0d821ad46678cf708ae4cfc38893e70c5e199c33480cb28ee150c9f1496997e633c41da904106322dca4add3410bee36641df8bfb09be1d5467d83b520820c645be494f8d6a1b0c5ca49218d7237420d2c3bf034922163aa8787175d15ae2a1872c89bf1bdc3778bf8834b069426f8dc5067e1d549a0856b0c0635ec485892112d241dc0949467110a0d6c841819512b616bc6db8bff129e35c24adcd7b26120ed4608895b17cd25a66bd8dc5067e1d541e388af28ce490446e83b51a0a3042490cd0f19fe2484672490b9bba371c6098d11129e35f2457c5c90b5e29f2442cc051b5e31c42d791288ad7069426f8dc5067e1d546d092fb1b1a365c377854f0c06487c6b444df834a0cfc3aa93410e6a180c58d84df110a41dc094835b04aa420c0ca856b115e17045f1946b18ca224c6368b65189522bea3688af121616ac6ba8dc31806253e1da92489217242c6ba8b651b85242e3aa8609226a30c4448841111ee0ed45f748af9ba636c46bc85ab13c915ae19f894f0b8251bc61688e70ebe22bc43c890b0ad615bc2088ce3112633824a7cd0b1a06346c676892116c9221619f8755078e253c44285c11f4a06545f1946b18ca224c6368a45231e312a442c75528da25a42a689e90b86082452886090c824c6445183b5110a424c5da4a519aea463c6e149e994de2a5454185ab16c925a66068db128fa35e41da8b40929f0cfc4b485c11f4a0654616894f112633845b28d00929f170467e8a5519c6152c81e84111c6d137e0d286030e6a2c6c19f8755268236644f4907702520d6c841819514a240445398b13129e16d46c98bf109be35924a7d129204a253c5f84b139b1652d45f94a739b362fec6d684df1add294667d8cef19e233e466f875d09563f7a4f4cd9926820f1c5288b6d14e631644f4819520221d7c58949e998b2) (q (ReplayFast.packedGroup 6 0xa41ba8288a8b703ac02d81fd22e1515e18480caa8ab14041f88444a37b12448de545385860afc12886e68883041c220544f83ca05028d9c1e92365513632f86e8a19b433439554478e161ca2a1ec70b0dd13d160b38f449f3303540364f3d80c2017479e858b1f3150ee3dc806aa86f41ac0a054338a4612823b3c767133d4f2e9c993cb0c8950a6030805d0b4225ca2a8c0f70aa2163aa12c0311349508e0cb913481fb03f407b8570a83f109c340540d8b82511aa03c76f00c201742ae86290b513cc602f805d0e9a1d141c149519e624de44a854038b1648329f6c33906c54fae38589f0a7cf0cbc39453e38eea499a9e5c4070a4612724f9c5810f8627642d589f2838f0edc0e351dd85f247726ebc1611bad295e3778a56a56b00a495a539580ae4e52990c78726414c3e042930ea2070154881510d83f244328d5c2fb2355413e34b904f0f7d375e0f08dd6a78f120401a806aa55720343dc8069000a09f2906c167241a11d483588d50022000c95552cd81024b329dfc04121914eb63aa9436a7531e2c3ab83af24d125f60269087026d19264be8648a747199c22e53a1840642c24bec53f188e4d044be8c8a990f43fc1e283c30a26032c07883e692fb25f435d82d7190d4d2e026843298ef0574630c34306ad192639386490f36193a61ac0ef2245291e38b90f88c9319243268a4723fa2b1e3cb8726948f19342fc8c61274230d489e897d03de42740658227148e1cac3cb8ac70b921dfc6454ac78bf217f46308ac7022e0edc2f88c770a9a07fc9a553a192fa4e66115938e8c4b18948fe50b18a9a045c2b890b1219d4e3e1e283c301954e0e1038640a7033ca474881631e9d4d16021807aa6731ba480486b2a61345ac9df52fb82a64ec296dc34519bd052e0a58382a3e31d1c3a48110824351c40158121034615848f840df81be0272928c66108461a02924c6890d06198421952478eee169291ec6a30ea148b600b80230865151e28685469a031dd43574bf99a022fe212fc66304be1a0a38ad29d0d561c2438a82c6a43f12ac9d252158cc61a0a8f8c14d022147463bb941ea32b0bbc1788329058d33e61348cf8a31f090460249a9a55e00c42e089a8a10b1c3c842872aa29f0a9416c51398d7a3362896c6bd1a8144a6a3f8c129fc34e0472c93831c693bee38486e899d71be43798cea9def1dcc9cc4ee99dd23f8477d82d11f5d3ba677482cb05aa3bda774cee9059a3eaa878c0b701820cd2877c4c30cc249b25b9c6ad16e64192868c301058543065b994869f5b03247d6508586020c1c3745011a4da27c27fbc301057d1f4e05c87d29fdb07cc0ab4fdfa92617042e28fd79aa61af45ad4fbd818a43c27d6c0bd06693e9612182c49ef30cfc1ab4f7783e6041c0aa4f358a8e1caa796c1f5036929466d88a511b853a867eb8ea1052a3fda741c3f5005539fe1fa93870981339e6738c9d0b8a32c2673c5c119cd3976263866107ea1a1a71ec16d1e4a4e8471e4e37828200244534dd781ee05026e2c32f05e105b66e28e4902da3cf26e2c16102c639726dbcf971f9e3a647f88f2d21de3dda6d7c32f05d6369e18582c69b4310042604d9980ba07e408593cf02b9365e1c18d9383f2055a680d4850b963402686cd0d19be533a6c5c3b5291536067488fed052a3f126bbcc051ad30c3c1434d658a36117a68ac58b2599343e0fd81109a1b0cf499c4d09a4064d743964d0792ca50cc6cd4d05a70e13125f8c03117e2251a680cc3b188217046244c598e5e31643944cf9a07e314c67c4cfd8eea0d143a84cf9824a0d5a67bc3f318a52fc65f88e651f5a3e8267ad47b28e9339e2e58c9699cb0e0c671c10b0ea1338637992ec99bf1ddc9cc4c718dda1c3c15f4c6d8d061d34330866306b63196092802a98a70d041a1802a868b0d146294c0f8092453a5f8cc0f17e13166289854698a70d1c0154c4d8a22151a625c031128d30c61888286985f30bc52f85cf1a6130be2e485c114c930b602b8f3498571cdc2b74c298a4a191260bc35d06b60cf41ca4963a922520c4b18da2982310ac1ad83410055219e3788866981f0a6c1478e6e84270ebc4c441a18342048410981da981706840ed4c098eee15841a3875093c305444f085a10abe117a603c26505e130163bb90d097f3523c6314bf397e6337467d85bf1a212fcea4485c50b8233524cad22d13292fc67de8fad1d052fb60268433067a447a081c103020a1d425f2c0bd018e08d24f7c21b279526665f28fbd05323a0a4a8c9510d7a27ba4a2c9450d7a26625f4c97912861af44bf4be7821216925f2c297054239ba5f1c75327592ebe1328686975b024c1764bab877647425b3c0170046016c0308439093d2d9628d84a08b8f2d9c5b285c70b623512538c5c50ba229c25d4cba90b5e172451d4ba997e216f451c4b898d862d525bdc54d132d2dce3b986aa96db4a040c54b679b2a29ec2dd8d3896cb29b42d68a8296872fec60185b1147d2d062d291f10b3d2c8e25093e300e92c4e018895c94fb322c6e1813d152929ce1f9846094b314d491e4a578caa1b5a52ac53f094129462558d7493d30d6c9c7835493cb15342a58cfc932310444c849d18c464cfa4e4d0851f61271610f8f66932f531c4704991881e34aa4b4c41112d125b62fe819892d3103c69049658a9a153c6ca495ba68a) (ReplayFast.packedGroup 6 0x444c3f588cf10de067438184ab11fd01960ef81e31d563b0c94085930b360194a828eb080cb4a042cc8e471d663aec7bb817f1c363b0423c858102be019408ec79b1d8901960329115000e4892032c5090d2e08fc04182ff00ba015c8278447052a0a4442b885d2226217c75a8eaf21ce1ef4475835f00ca21644e2815f02fa489c0358ead1d7200b40ef81e31d563b0c08392810b36164c12283a9223e00aa032c0d300ca3ab408e80f5223927167bb8eab03be3ab4076908f138a46e2aa8c17f1d6d553e34b83eb0a12113212dc23d04b555360658a4723fa5256288872a997332e474c8475202532e6234846f1d4530be3c38cb892c7258c61794950ba2172c53a5485809604da88dc5c90b9e367232dc3b10cb516462c8859721a93d0e7ca8e5902d63cea788c16b02de05c47884ed181a6446a166c2cd05a20b2c76842cd9d960b347a14a39947252128d2c7770b4532e63c4878b19713cce8d28f3309aa3afa8d2c4d9099a3af28c7c0d7234a463a753cea71bc1552e27d863d08e214aaaa4c01d08bd551e027843890db13348c786d510c321b443084aea31f13348c7548385fe0a648b052eb9b821b0c5c24149829204427d0c3b725d539be38494829ccb39bc14c82931cc939be7d0829f1cdd3bae0fa83ac843308643274e278c9a43b2711ceeb1c4e0a5c7114eeb85320a847754f9f83ee178c0d84aa581ca13c46264a21954a2882793ce331cdb3dfc14c8e529c670a7c1498e5496931d441d386ec954b2a94104820515352a965a48203154928865168a21040e280a718ce311c65398e08681ac9c633c9c14b8e309cbf39b47cf8e5f1cda3e7c7314e6d853a0a7c1498e6c9cbf0a5c72f5545876e0ebc56655438dea2f3a1eec20907ba1902aa0c3b5076e2acaa9fc1970a9a224e3788892a8871554a21553d89221a02a9dc3af0cb70ce432d4be38eba2f8aa46c74b0e8e5232a9cc54b0b5e15c2852c54d022e15c278ed025214a4082047c08f1e3954de326872ea6ef0ebc9bb4d6d89561bc46b685d69e4f0a641508f26a75310449d453478eaa4d1a985c2a527493c7e3a4874d0d513c6641190209dbb4c2c78c41bf9dba3d740df8f1e9f3f0a64150829f1f3d54d61d9878b040e4dda76fca55046538960df8ede9c433894a9a8e210596389aa9ac2cd05a2398a97cc74925f119ee757867b1d7154ce37d90a69cf7444c2234e6191c645a489b4e259c4a398416a8e7aaa071db43329502aa6315742f7552f8f0e1bc4462544b8eda512aa96c3ab05d9205e15a88172a570bbca94c0e3013546663149198aa4f41a47bc804b2a1d54961dc88c4a567039c95955238f6601a2277c4ef2465548631791fc8f871f0c4f1551f9b524b3c6ec551d82fa168aa8dc0e50e5d54666cf85cf14f1545e2e085c9150d545641588e094ff172453f55138a861cbaa88c45b0b41543e15a82bd04d554361458fb70e514fde1d7902107aa0a8c9fb550b83fa18caa84c78b075e41025f3cbe71681541e18790d9050a092c1aa5505861e4d5a200c4010bce13228a7c3b1229d54063a886b321aa5402a81c71b0d5146de00d91b6aa030c3c1bb8284a9ff011405054fd861e0dbc9ab54fb92a20b5aa7cc34106a94b6e96d802aa9ef147c28b9228a9eb1db438d86aaa99b035415094cc90c7014c06a82f501690c7ea6e829b063d105e4a08755160240fc1ad40df87da12bc4318416807b00f406f526f808e49baa53c5c1294d4c1e2a793068bdb17b41d64efb8cca3beaa79c70924513b5e0e181b91dad53c66e08a930b6236aaa77c693296940062849000a9db0c3416354eb8ec653a613a93eca9cf143c2315125a24a408280bc75711893f6680b8fd10d1e3f6280bc6930d22405a78dcf1b1d613c8600e80789e3b3b0478e81bb1e493c6e78d81bb1e41539675c8eb11d76142411d83eb08d6413aa71c35307cd537601994dca70b0a840384f49806601aa7a2c2951e913a1e9c2817102ce3d3a721ce4302e2059c7a64e439d0e390a720ce4102e23d12743c1691d0d390673481691c81538614a92aaa9bf093c15f535b8a2e4d6a8a3c24f21210c7e8a3831ea9bb0a6c03454db8922396aa31c50d28c5533e00c94cea9b30ce41cf54d794de35d409e8c54a99f009c21a54cd85ea0c9257ccaf9142a082456c54c7a21e0b8c129430984920c241424fed820e3fb2a62c0e70469530e6ea8da50b823782a60c51507f61192a5ec49500f152ee34893651022227436454b5a46e111ca56c00d0026240a6dec7450ede1ba46de54a980aa015c1b3549982f2525e07f815885170c44145549183f2056aa47c5c92901321e1148623190e193a3d6c7ad1d49523638886a8a31f13e42944b0d98a600ac091835692bf257c16b8b0d17d61af49a08bee9aef0e1c19e918f1aed522e097857ea9131dbc3ce8629290f145c2604ba98e9e1d242d14a39975228f42e08a38a90b2fec60985c3147d2ea62e785c917e92d0e5d48b42a90719943555387a70e1c34373547f870a1daaa3ec3b3118951ee1c291f6a4970ce41d9924b0fe6208c1cf5477809e3a0a6bbc3871aed42b685685d8a14f1d5485344e98f1608141d984e8a8eb378ca37c6f51b1151ae15d82ad033107ae0f580ef2211519e0f581aca8cb165c2c8824e8f97014c3e5545da1aa0a221bacf7921210dae1b5846513d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1a9b2c0ed1d5a03a470d816703c2020c02980f11d7e033423a920d0b163d2476187b3114e0bf408e5291819a03a470d80f11d7e03b475691f91d6200a40b381e1017a117c23284670b0216447608f491d8618f43d988950c3148a627c84fb09fa3af475d8ec30b2253028fcc08305f60a44ac488f8a3cf057c0b3916f82aa3aa2153c2f505960c7c8b782a682f716042c5957281bb07a40f381e31d523aac756817b01ba386a857c8552aaa40b480f8ebb0d1611ec2255051891e03543d9886b270a05c47568369209f13f431b95629d3f0c5429181ff0f8e03ca71dc4fd20a1203627f8ebe9013202475882f7075607f428d879b1d8a178c7cf81b521be073c2fe860301ea3aa475686330b4e160475e8ec1010a14140b4843e90130eac74f8249253a202484a901f24524d443018f9e89cb0eac74f806103fa146c94b80cd0616139475a80e92572386c7578167101a3ac48fc8cfd86be479c75b480d86122026972877506ee1a7c3a8460f8c1e3ada3e3c0eb01d21cba272c3ab1d3e146c0fe929709ca3af483285eb2782165c0da86e5215d139627283ab1d3e146c0fe92970f8e3b02402c6cf058d1f1e066805509f2021405a8803075605a431e87c7042206dc1e992c5252249f400c80270cca33f2272c05524e2359475e80271d824b140b481b70f8d096e2c080eb209e139475d850f04b61a443f0425b80b62024406880520d6050400191430f9a07d494b8eaf01963acc182825b1d691f869b287cd1d5d0046008801302821f8413e44e58b02413c07582ff0d2e1424a1b92d12a9e113475e8eb907d2143427280431c7550de42d885d20d6439c0a0800f801e09f2827c467092a125c75d8eb907d61424aa7904f10b6003ca1b558d80b6563424a85a1052e56468e78eb4ab1b03ac3e682931d5d38de437886b0fbe38daac0c05b01d2032a220c5fd08810e061c0958502fb05f475b516785ee0bec75a91671d650e060a895811d7e0de41c0958d1d761424912958f86263b12ac6d20b208556060a8805d09f2560475e558b86d2562627e84ff2b0f0474761558586e2064aac1c3fb2085560627b84fb09fa13fc75d8ec31d8a0fec22e807320c555fe1488eb706e63ac2946d11f251955ee75b83731d5155e60fd815681bb558402c8eb501ba0a6c019806d0f66215487b95791d620bdc11d946304f63b141af851f0a323b0c75e92c928aa07a40f385811d524a047555579aac23ad406e829b006601b43dd88270f662154abc868b2af63b1428f85191d863af4a2a957d8b063b02abdceb50536037417c92e506420b2c7595579a2b23af428c807f1d8955de07383691c36558414d80332ad155d614f8033246155ce0ae8ea8aae3092412082eeaadf13fc762424b8482092c1ad556d9d663abc75a82e9059655b258ac24d04923acc12a80bd01ce03ac0748eb505d20b2c58a84930d0a19ecab6c29d162d2c561248eb305963b0475f8ead0c7a00a422e85910c9e0a7458a52258a0e4894761556b87ca3adaab4c0d700d95596073843d0a46559424c807d2acf061c75b55658086416c75b556381ba14aaab0c4711d81557e1b98eb6a7df1a3c75c867b08da4a149f786c8aabb01bc14c829f1d62556e7f48eaeaaa7119c2399552aab30b841ad5557861255561b78eb6aaa7419475d5505874e3b6c367871f0dfe3b129e2c0832789520e759927d1d550836075820d08ce1f32106c2ff0a121a5c14b820d0d2e1424889880b088e004c3df546381ba0bfc14a84752001516e75c943989ca518a9dbc0d903c62142912c4fb28b63afa8bed17d1d66201c40888410e021b3c36a8ebd240f17ac83c517d8a3607f402d92970756039c75681e11d52178c86f482581461a4414b8807102221048ee86cf0daa3af48be9078863b1a4414b82f700ae08e40058013000a08fc759830b05820b1c16483ab06423aac41291130f6e4a140368ebb1c360c74761850b03ce46e218ec0610616146c0fe945b252e3afc07384ff063a077c75651dd8d220bdc37f48518d220a5c17b91b9010602040058eb31d56214413e83ab06160b2440882c3108247563678700a3730bdc02b89030f9e437411c823f119e0b24759870124f6424436783a720fd460634889c5290545f60ee80b1211e148c8c083691d5a077c0f1917ca30314540308691052e0bdc94b8eb3047e201c428881121ee0b2c42087b31d5e1c0436793e509ca3ae491591811c3545f676185eb1d55423e37d94389c8f38a475b49c58002002c90348ff810a13e48b048eb82ba4d3c08492129173019475b420185363aba03fc07f040222e48ee4201840222e614b829d0d9b3adc758860fa1fa3aba100c68f08e60be427d82010c1e111a100c2f90d1e11cc27d82010896183e9db885c84030be434784fb041a0fac75c8013000e003417c80dd00fe0c841da82c90d1e11cc27d80591bd637b43db880b117201b413e86c90d9a386c75886710dee010c8be8eaf05963acc72786cf23aa210442687d110d614ac100860f0b6a4c6203fc68f05f213ec03f882090af11dc760459b9d6e0ea60bf8e1b033b11e4760406583ba0194756911d02fa009c07a8109020e27140ad8eab1d6a16040f38ec320fa0f847b38ebb1d821e6c05d80bd01ce0da42388ec507a2386c3118629072e08c40db860309823af4a2a885710ba) (ReplayFast.packedGroup 6 0x3ad41cb91db112e22643f580b510c644dc17c8eb31d7a39447624611815e01961b880648a4f386c24586371c8e3ad406b85271e9201c4757829925c63ac2293c4fd01ae1ecc3de889510ea18442934e479c36122c31b84fd01ae4e148a8956290c3057c72346118996169c2e98610908313fc2918ebd1e66448c36a83ed10c119a634882ff053209f440888412b35116e36a8eb2804319a437d8029004a02340108ea902ba4d3c22d877308ae4354860402189fe035c334868b0df600a402a944f00423ac418182490d4e4d5c759808305fa1f3c45388cf10d61c0436786d51d7a145494a84c30aba132caa985288043513c06b82390042023417f930d010602147598ebd0602090c28a8eaf2b02032c70d80ed05223ab413e816721ee1ecc8a4530d85fe015427f80d72619513e01081e903c23b0c756851b21394b3627f85091d7e236c75d51df891a01aa8d1c697088d3e6614a8f98a287035c74f954b1d753a7e233863d1d3e3b0c27e95629d3f119c31e956309fe3a7c762512381ae148c75e8f3309f2149a74fc0611d3e418a824c51d011a3c86183958090a70c4c02d808d01d21c5c06547e1860e448a23bc0d302e201aa0eec1dd1d81096e04182cb21b9077601d8ebb08ee07743cd8eb501d63aec76288330f9a3abc14e91a283bb016c28880eb011a032c75d915d060e3ac434986ad04b62d7a01dc1dd07f63af41f98eb907d21f8475f8f3309f23afc23f80d708323ab4760863d0a4e21bc429803b1d5e415439747e183ba03ac79041dd8a3610647568d6508ba16042cc8ec11d52077475886a51d8a227427287e11d7d139627f84e4913b023417982f911391f8602d808d01d620cc3e6945722ba52c433d956c89cb078402a80d70c7a122471b852a83bb1f840ee8ebf0a361064756808d04b6139417982f7113b560475a44e59aca1a2c28d845d0b02166475481e101ae4f149668eb309ca3aaa3f0c1dd1d7e13fc08e425b85260a5c75790551d69077628d845d0b32047420c8ead1d520784ac6825a811b023475f81dd03de3ab40fc81f503fa3aa48a18ec32b563b042c281410fca226c8ed40d781ae036cad8449788323ab20fdc6931d610236ace8eb10172513c70d84191d5a568c75a849705263adc75787cd23be3b0424a81fb1d523aec42d906b0119125ead18eb5289e386c20c8ead2b3a3ac405c889d1d82125c3f281f91d5241240468ebb092a1f843928ec4811b05a40465049a89e386cace8eb101721a4c8248ebb003a52f244ecec11022125e42f81fb289e386cace8eb1017220cc03c8497003a412224bd44f1c36568c75a885f03f6415444e8eb90cf6120c36441fba89e386cace8eb108ce125424b8ec11d763ae43498f570b06161c0fd8ec2ab47513c70d84191d5a567475881dd052e0bdc06c95a308ce125475d86932b4e52d2824c68b0d26412475d55a3ab3a3ac414b944f1c3602e441987cd1d7219ec3448b5d09063b020fdc1fb1d51513ea2780d32b51513ead1944f1d8156de1d79124a89f5674758829903fa3b0c24780710f661f6c0fc81f51d523aac2c29143289d460614c82ff230156d612782c6ab4f141cad351d7858e13241cb91d6ab67036406a95b19d5a106470d408d83ba07e40fa81fd1d52450c0468ec2ab3b5554ace55af9d5256b620c8ead2b5705a476055a983de3ab2ad3c1fd1d855546aa88074ab4b0a7c75755a3ab423ab40f692a8ab4305c4760559f8b16112aacec0c504960a129b4c5851d8146461af8284904b01840659297061e0c147598eb11d6a020c11f919101aa20949b4559b85fe13dc38255999d52565e2c38ec0ab2b092475982411d5e1604014802105fa3b148fc90631d86162c75d86a52aeb147423251f985fa3b1417a8eb5105247e2ab2d5650d160a2aab3c1f902b9559605295651d6a435caba8eaeaacb0bd49b753efa7de555c75953ef85ea0bf475a8ec501e2144c8ae536f86123aca999c5171d8545fe076917e895f13e41f684aea3473ae41f593eea0b7125479090488833416c75880e726663b1420c8eb52ace1ffc03e80751d5e119c021829326dd1066ab384191d760a5c073807d2346119c24994bb9d5e4dbe33d94baa6673ac4073936f1d6a106475d93332ace01f48d184930cf61a24ab64419aace0a5c76095651d7e20cc75c83eb08ee1a4c17b80e700ea468c0168eaf0cf608ec20c536f80b61c9475f95651d76147484e505b9d6e0c3c1b7936f20b5564e905845ea6671474073805b26654dfe00e9458a3231a4c3488ebb23223b12004c00900164dfaabfcec50a12142c2828ebb1d863af477d862920f155ce6b18ddd0b7e36b2747c1e12af520a63528ebb019a02f405c80bb1d1e386c07580e72b023afc7568eb505ea0b2c14e8321105221d4aa58ec09d1f1a9475d80cd006611ec14f806d0f763a3c4138eb527830bd49b2c2cb06413a3e0788ebf1d1e13ec27f8ebb0d4a3b12948c58b24531e6c76150e986fa0574671c10919c53a3e0768ead01e23afc019848d2ad21ef443a8e8f1d8123ae0748e1b006603c475f80cd017202cc27c84fb09fa13fc75e8ebb1d863b141fd859928b2530423388eb0d4a0d7cabf8eb104f643a403651f981d2386c0768ead01e23afc05d91f91d624a449148286a52303a470d80f11d7e03b475691f91d6202ec9b28ebb2522)) (q (ReplayFast.packedGroup 6 0x1064086810f1c36041c75882950286051a13bc8251d89050e02b8ea901ea16049548142828f02ac01384650d16484c13f8ec504ee2042083c30f020d04fe02b8ea901ea04fcad692a91c35042e18280571d5202ac07a801f011a032c46d9581019a03b475f8e1b1d5a059c0f0813f220641ac00087b923bd041e00f808d0196015c754802503d207840f28ec31d5a3aac111810d092e0a1a056d2cd1d8a1a94143405780ae563c02b80ad016b0c1475a40ad80ae03240858109004e009405a8eb1015a3aec24b846502a60a22056c0b51d6256cc0a38e1b05423adc0838eab0212042c055802506e602b4144414780ae02ec00c9550816b0a5c05a80570156051c761850b0d2256cc9e2858986163aca2b6d5b30d2e15b4757807f041a3afa1ccc48f1d81051ead980ab004e0064012814709fe142428286171d7e3aec75e868b0b3246ec8de958308ce3ae470d922b29761eec41388bb06424aec3644147816a051a18ec46722c1051ead98850816b015c06480bb020e3aac055801f014602c40f381df1d863ab48318419213a0c3c7628e1b1d6a3ac414a80651d7611ec8004065811a209202bc01f011a019406583991d8a015c75680ef22fe423c75a4057863a3af41cc8ec5028e015c30b86130cca53d202bc1071d56077c34a831d1d7a0e647628589003e023403280cb019a051c7588057010202ac07a8027004a02d43e787ef119e4f143838eb30d9e475a34ac3991d8a051c3488eb0863b0e647628589003e023403280cb019a051c75881071d5602ac282831d1d761a5c3698ead03be1a52369c0cd08320da434cd5612002386a18ec3991d8a14142c4801f011a019406580cd028e3ac402b81071d56042c08480ab004e1a64232845d0d161db423387510cca4c3c38281df119a3ab4405917f04fa0c7475a469987323b14282801f011a019406580cd028e3ac402b81071d56020408480ab0b0241f476181e70baa218405a469590ae52d21ccc589003e023403280cb019a051c7588057020e3aac040810b021202ac07a8027004a1e5c3cd87511d86079c1cc8ebd0a064b242ea80b50f9e1f4441087ef1132439c43291370c360e5c2c08695058e3acc870835f07a20f4c84c83251d691a563678665096a55d41f88eba8b1301940a384b18dc23ac21ccc6df25950cb61b88eb680cb051c758810702120cb40328399052e3ad475b83ad23c10e660a38eb1065a019475981071d56042c1cc8ebb0a36145428e8ec30bde3af476281e70baa1b542588b8e87331e9475f81471d620cb40328eb3047e13dc02b81071d56020405580f51bd637b43df8ec50a3e14647618ebd03ce1754ab083f1016a21643e889030fde444c43286950d3244dca2a84b507320e6c2c486d3206d1efe11f84f7020e3aac05587bf0d2e20449e2885f03ce1fac76183f10a2e3af23d2c32d00ca3acc27b80bd028e3ac40838eab0156143c8e385111d763b14761869703ce4f12196c0bd028e3ac4083810b01ae1a7c75f85110a1a17bc1968eab01ae3afc2868ebd0a223b0c2ea850f1d8a1ab475880d71d7e143c75d869717190cb614c8e1b23ca3ada032c4f701560cb40328eb6865b13dc0a38eb100ae041c7558081021202ac05a87cf10b21f443f790e7119e444c432832d1d8a1e9428a850d1d763afc34b87eb00261efc14b8eb523aa0094aac82c08fd713dcab084468f4b041c7558081015613dc0a38eb100ae02d43f787d110ca0cb47628859222603d40128ebd09620b1c1cb91371d86146c75d869707e2215c22344b19d7a3b1427b80810156015c3e8886510b21edc3e788cf0d9e27c425885d51d86146c75d86970e0112c627b8027003212d425883f107da132c75d8eb90a36143c21a8ec31d7e119c2498e1b0fd60a64038432d89ee03d4012851d0a3e146475d8ec31d7a175489b83f106591b86046829705323ad4ac08e1a8d4f1b7c3ca87508d3f007c04680cd01ae032c2898ebe8c2f0424083850b0a1214147618ebb1d7a41f4a6046138212041c013801f011a13dc28584ff0a12130c7618ebf1d7614b483e91ba828f557c0a344978d3e1a9c3a8432d896a0e5c40240ad815a3b14284868b010211ec45c87a685e7009c01290950d4a1b7c1a38cdf2ae9051e0128284815702ac1798025050a555405540af828e41b4a2a40ad8d3a48f2055c2f3003e00940468eb105ee0bec75a8eb3015602b449f82c0815b3ac417f8ec524523ac417d8eb305fe3b143718ebd0d9e02b41d58eab072e0bdc75a808d05e602acac08e1b003e42747568e471d7e02cc05780f5004e18ec2ea91370fda1fc43db8865113612d4309800707e2160475d94591d82119c23b40ad9d620bdc75a808d05e602acac08e1b003e427475680cb1c8e3afc17d8eb305fe3b1405980a5004e009416390910dc20cb41e8834719be1e6c44b871b1d86042caba8ea928063aea055ceb105fe3b1428c8ebd0a3a3aec1f8851f1d86007c7238ebf05f63acc17b8eb5016602bc05680ab05e603d4012871f05820b1c170839707563abc755823b0baa44dc3f687f10f4a226c01986171c3618ec24b4e4785fe3b14046851322cd225e3cb86e10ea1218e3ce87450dcd218644c861a8fd7057c02984fd01ae023476092a902e2218475b8ead1d560dc41f091210102056c01380f50b023d9c05d80ed07a2) (q (ReplayFast.packedGroup 6 0x3ad4ad980571d520794055808100aa0c743e8889b0f9244140318eb706be0a0413b8ec50f363b0c1b98eb302163ac411f803b1d76015c754858b03ca02ac013808d0c3618642e985d51d7a132426086cf05560e5c1e883e11d5a18ec2738ebe86e700ec75d80571d5209dc7628eb50f363b0c2c595b303ca02ac0408055063a1f4444d80270c36174c2ea8ebd0dc6132218ec2771d8a00ec75d82f38a0e48a2031ceb50502042c758803b1d76015c754801f011a018c27b84fb244a032c1b48e1b11a63ab2031ceb52b66018a140d58f04ef042c75880571d520794040803b1d7602ac34b850904ee0a0475a856d05e6386a140c30504ef00ec75d810b1d621a5c02b8ea901ea007c04682770502033406b95b301963afc75a85110a1a3adc7618ebd07be46a4730428180ae3aa40858eb100763aec28481e50156020402a87cf119e1a5c382427780763aec284810b1d621a5c02b8ea903ca020402a80ab01ea007c046835f02821f3c3e891191202439c42f858b052e0a047618eb5002645cc22384731d7d050601d8ebb00ae3aa407a801f011a033406b80cb1d7e14442868ec323b23af2085c025015b0c3c03bd5550509018e01d8ebb00ae3aa404081e501ea02acacb9118807700ec70d80770d1602b41af80571d5202ac00f82771d623adc03180a303d207840f2813b1d863ab4755851b07c249f484e8eb31d6a08fc14a827d21ee1ecc085406384ee3ac401d8e1b0532009c00f801900ae3aa405680ab00ee1a2c031803b1c360bcc1af808d1d6e050475a83df07a251c446d8ebf01ae01549e28eb324fa3aac08880810ac2240c8b087cf0476119c4678eaf2a0a11720a0c0571d523adc01d8e1b00c601dc34580ab01ea009cad9829506e6147418e83e11d5a059c955906b0282160422e8467138a458218ec07706e61a6c350851d015656cc031868b0076386c14a93c51d6602b4179835f004e006400f8025011a0f4493e939b1d561174040831c86e756cc03188511d890bce182830b1d6a3accad98295278909de056835f004a4a4a01dc03b00ae3aa420c8ead03c2018c03b801f011a115424a87c71d7e032c06b8313060a0c3c7628eb510a23ac201dc27700ae009c00c803b00f202f422e90710ac2168a031c0631c3613dc03b8027003e02343e380cb252e0c4cabf8ec52086203213bc0572b5d018e02b82772552018a13bc4f7015a0d7c012808d04ee02ec15082991d6a45747584277850a0dca031c063014e042e1cc807080c7018cac48ebe820f13f4ac34063804e13dc07a80b100ae3aa43d987db0282160422e806300ee023476085851d86041c75a82a102161504ac58633031617cc9a094fb0b5616d453d410b8f6643dc27b801f011a032c085830f1d61042e03b868b003e023440392971d65041e00f91ce80ef015c75480f5004e01dc232845f0b02042c75f84951c364aa408380b1014e05048758400820f009c03b845f02163afc24a8e1b09223ae401a80572552119c23285811d5203d400f808d04ee3b0c0f48141020e41ac06680d50f72032c75a806f06060dca13bc10b1d7e007cac8802700ee117c0858ebf092a386c02b8ea9003e0234ad982a1020e078475683690287418c13b410b804e01dc22f80571d5202ac00f810b1d86050c70d92a905e602c40f081e51d5a3aac84e8eb5101213947594529806a035c8c785291d7a132c9a844e59c36035c2338deb1bda4e1415087bb0f7a209c43a94cd064214a437c8bfc85e7009c03b846500ae050c70d92a901ae117c23385811d5202ac07a8141020e4a648358ebd0f720bcc038837385323ac20a1c02700ee1194760845f0b02015c75480ab01ea1064ad68ead03c213940a08ec50fca412443a8e9f1d69042e06b802700ee117c23384650b02015c7548055015607a427e81071c361064ad68ead1c6e23c2083c02700ee117c23384650b02015c75480ab01ea041c0a0910720d60004a1d410780ae4aa203bc0ad06be015c75480ab01ea006401280c9017a13dc28d85150a1e14741468ec31d7a3afc7628eb103d2021406b8eb7020e441c0af810b00ee3d9c70d81671d59042e75484672b5a460470d410780ae3aa428d93691d8502b602b8ea9015603d405684f70a3614542878ec31d7a3afc0f4808501ae4da488c40ad8032041c0568ebf02164f4c70d410b82163ad4ad98027020e117402b8ec12552050c83587b9091e4e12085c0ad1d7e009c083845f08ba007c046810b01e21f848b1957e815b009c083845f0d16117402b8ea90156035c1b98ec31d8205a470d861302864aa42458eb50fc641ac05690e70f723ac40358005050105a620c803b02d23ab2309c027020e11747608057028641ac954848b0f72185a1b9c0d7004e041c22f868b08ba15842c080571d5202ac07a81e909fa446404080091d563ac40868496820f015c233810720d61ee43098e1b06e63ac40568eb52552185ead9938488031244954910b1d710bce02b802509fe13f47628ec3212a0bcc1a3920708020442056c025011a042c18180ac86e7184c70d810720d61ee43f190e708ce02ac0a383731d6a029c0854613820e1f9443a8419092a3ab475f8ec122863ad408590492add0dce23380ab053204fe09f806c828f0a547cc813f800a09ea083c0571d5204fc05881e103ca042c7568eab1d6a) (ReplayFast.packedGroup 6 0x3ac412580ac82d305a4761850b08323ab404693b7088a3ad20b4c89d08323ab40b480b103be45f47554169889a3ad4ad984411d52214427f8ebf1d8212540b4444d811a111618295808883002475b817f22410e6617b84fb08e61a4cab1886f2226202c8e1437389fe418c76243618a323c8218ecead011a078c0ef8ec31d56145c22085eb0c650a0620c8ead0c7a3b0212dc4fb08d2467209fc4191d5a13ec28f8ec32ac218ecab140b59d763ac417b80d709ee01fc76285190a3e3af4761956129de002404681e303d23ab475484192afa386ca2a885d10be439c3de8071027e057c05a40dd862a3b1428f8ec300b2035c27b824104923abc75982f504b607ec06e42779d6a56cc28e85151d8a3af4143824104923abc759829d242d07ee0f4957a828b01b43de88750a5618dc76041418a36050423285911ad10506760848b01ae00a41f483f307f63ae475e84f925ca30c4759886d1d8904e6aaa8fb6821f1ecc40980bb25ae3abc066808d06de0a3480f8239054e3aca069c033019a11dc0368ead053603b475a40cf852a0bdcad98009011a1edc4058071028e057c95480b586be0552053c65f0d0d02969628eaa8147034c756817d2b663ad406b8ebf011a02d446d8ebb08f6033402e87e11d8a1a3c8b980d31d5a45fc004815702aa043c5f287770b3e14c43a586a914d10046ad98eb501ae3afc04680b511b63aec754959725523aa4ad98eb501ae3afc04680b511b63aec23d80a7014602940678ec322e6144402f8eb10dc21a4c0089437088d033e9548ea92b663ad406b8ebf011a02d446d8ebb08f6029c05180cf021a567c02f81fa819f11ec42d885f20d61ef40a280cf06be000caae410fab663ad4069956b1d5902d6ad980b4821b023406680d71d7e56cc75a87e11d8a236c0658ebb0a1a042c1f88ebc80ef0c0c03b410b88f64a1207ac1e3259102ae2488eb9006a119c2878061011a032c46d852d019a3ad49f2806d0d9e1ecc42691dc80c70234030850b1d8a140c75e80a709223ae401a846700da1ee440187b301623b0461a852d1d5a4f940b886390d9e1b8c1088eb307a646aa02bc79b1d863ab470d816702723b040c58639145900ee07887e08013009c01d8ebb00c63aac086810f001213dc28485070a023b147618ebd0bd61a9c264400980ae3b14004922880af0024761831d02820a040318eab00763aec02b8ea9015603d400c801f011a0d8475a91831d7e042c75681e1241a386cac080e90a2e01d475e815f010a441a085c277063a0024761801f00c63aac1b08eb523063afc140810b1d6202ac01d8ebb0d2e106496083e32ac2386c28b8fad222a0a4475e885d1d5e233c170845b0e0109de18e80091d86007c0318eab06c23ad48c18ebf00763aec0858eb10d2e050414080571d5202ac13b81e11d5a106434c436180763aec0858eb10d2e0024761831d02820a0402b8ea90156007c14b827703c23ab420c922f1c36518c75f431d8502042c758803b1d760c741898ec50d2e0c141858eb51d660a5c03f88071d7e204442f92d12a9e3af48238eb8863b563c0318eab00123b0c2f58ebd0ba60a040858eb100763aec34b92d50daa1622140c03b1d76015cacc4141803e023406680d70196144475f4009804a0024758830f23220024758830f00ae3aa40f4803b1d76162c0318eab021e043405580f5004a46cc3f2885f028244640418085001a3acc75e844d07561a2c94e828d0dca0dfc3a84141804a05040f5c68b050d00260f5831d1d6a00ec75d82811d8a1a5c18280571d5207a42c580ab01ea0504004911883d707ac756831d1d6a00ec75d8281060a181c0318eab00ae3aa405580f50032007c046835f1d6e0f7c93e8eb32826020c1b080cd01ae034c0658ebf1c3614cc03c436183d2162c1b0910683d70c7475a803b1d760a047628697060a015c75481e90b16018c75580ab011a07ac04180091d660d7c75b83df07560f420f5c31d1d6a00ec75d82811d8a1a5c182808d03d60dcc67e814083d70c7475a80631d56068c18284191c360c7475a80ed00763aec1408ec50d2e015c75481e90b16018c75580ab003e02341b980d71d7e07ac75b8ebd07be0a64471822d02be50da1b9c03b1d760c7475a80571d5207a42c580ab01ea02348838eb702be3d92140c31d1d6a015c75481e900763aec2c580631d5602ac07a808d060e1a7c140910722320dcc0af835f1d5a0f8c07683d1034608b2140c0631d56009c0128083010a3acc1408ebc86e70c7475a83070d3e015c75481e900763aec2c580ab01ea441c0b388531c350c7602b8ea903d200ec75d858b015603d4ad9831d1c36106475683991d8a0dccad5910686e7009404180851d663af41b986e329d90e66ad980571d5207a401d8ebb0b1602ac1cbc697052e09da1b9c06307563aaa18ed5b300ae3aa40f4803b1d76162c055829505571a4c13b42818a321b8c16381ab099109de91b94ad0899018e03182771d8a015c754808100763aec055801f011a0c1c34f82810196560407680f11c363ab475f816709f63454914428184ee3b1402b8ea903ca020401d8ebb00aa02ac27b85190a3e144c3e88ebd1d863afc42f828080c709dc76280571d520794040803b1d7601540558eb52b660c743e8885f00c6146428f85131d7a3b0c75f828187e2162cab0844480c7)))) (q (q (ReplayFast.packedGroup 6 0xbdc0068e1b052a56cc02980af1d8a1a5c28483970742240c48088a7000a04f4a9140af802201fc758800d1c361a4c1d088fb245102b621e801100fe3ac417b800d1c360a54ad9808d28c602d423a84fb1d8a02b4759830d0196017475480af120e014c45388590f9641d43d9880b000a01c409e827a815b01fc758800d1c36004414a94631d8a10f405a8313015a02bc8f98ea8815f07a491440ad80fe3ac411f808309f6003470d847500220bdc14a95b300a6002404688a710b241d43d9880b0b0201c413d815f027a055c754407f861e017c046807f1d7e442475e80af015a3aea057c07f1d7e017c0469174815b01fc75f805f011a02b48b88ec2815b01fc75f805f0a020044ad9800d1c36023406585131d8a1a3c17c88fd0147028c75b407f80be004418a800d1c360234150848d019602b413b8ebb00fe3b1406e851f0a320a347618ebd06be07ecabd858b015e5154001885f0f7a010a056c0110a460c540568ebb0d4a1cb2056c68b09ee003470d848d00220a84ad9808d00fe3b1428f85190e3a3b0c75e915910ba444c42f882710de1ef4ab188f1270a18d4756815f046a0f4ca6683271d660b24727401180223ad2051c61103d23aa2037c30126e5010e23a9568807712048c74021a3ce3ab2008c0110d1604fc008808d0d221a4c7628ebb060e359a008c00d1c36004402f8eb1053225549bc8011801a386c0088299053e1b32008c03b1d8a023400880431d610046051803b1d8a003470d8009011a457427b80211d763c7c23d80d71d7e143428893ef1d7a3b0c1f8810b10be1ef40a290d71d5e00cc056806f0022057c0aa4145801a386c042847b03f61e9c1be801081af003470d847b0012035c0568eaf21ae09043ba928d1d72096c01a885f0f7a55a2010c4f70606002404688db0a36116475f8ec3028a00b48338283004105160068e1b0606023446d8ebf091a035c0a240a3814604fe09c8eb0821b435414340ad801a386c23d803309ee0024046923100da3af43d9851710aa3b0c225959f2af605ea051c03b1d8a0234021c043060a032a021c2ff001a386c04680c909ee010c02c8ebb11b6146c28a8ebf1d863af424688ff0cd2079c11f8eab1d660eac95c823b1d5d016623d87a08087003470d8009011a004408680a310ba057c87391c102a900ee0068e1b011a00ec1838ebf0196035c28e85191d763af48ac885d21ce1c8c021923100663abc9718eb1100e3acc38f92b907560e9c76d4043801a386c14c829f1d624b8c757400d811a016c0568ec503be00340218eb5060e1c4c0654043801a02b4762805b011a083400681df0d16077475d80ad1d8a016c04684fb08e6084418880cb0a3204fc75e886f07e239ea006c1df015a3b141258eb10d461a740748eb501d63afc0ee8ebb08e613ec345808d001a3aa4140956310de444c225858121d100361258eb101d23ad40758ebf03ba3aec23984fb019a077c345805908323ab402d800903c20a74ab1886f10d6444c223825b089600341f88eb9114e3af402195951d050a760568ec501d63afc20c8ead0c7648a2125c1dd053a3aea0efc1dd1d76077c758824b053b02ec05e80e901d61b8475a8ebf05020e62125c1dd1d76077c7588693015a3b1420c8ead00b602341088eb500760c1c1b08ebf01963af427d84730a3e0fc4761844720a623c2108ceb103ba02b4762805b011a0a5c10880cb0a2602d475f4211815a563a106d1891d7d077e0568ec508323ab402d808d06220a2c9728c3125ae3a3c759801b1d5e077c065807500f2057c233957108323ab40568ec50a263afc28f8ec30c76035c27b808303ba3aec02c852b1c7621c417a88031d6a08441e98fac83bf020c0ee8ebb00b2033407480eb1d6a3afc17a82cb053a13ec86e41dd8f8e02b4762851d00b605a604690f8815b016c00480ad0d161a443478eb11d764b9475981691d7e035c27f81df1d5e010412092d7005602ec1f483f307f6077475c8ebd08ce21b20efc0ad0d1e3aec3488eb10d16077c05d8b15050d077e056868b0d1e3aec0b48ebf09fe035c3488eb125ca3acc17e84191d5a02340ee846709263ae4760863d0a5621044398515104e457475a829d26c9077603c92832a9105a6075905a815b02b40b48ebf10663b040ef8eb103ba3abc14994e483bb05a475f80ad1d7607740ef8eb101d6016c046820d1d6a0c1429980ca83bf092c1d081dd015a3aec28481691d7e20cc75c846d07d6111c42f80eb00b21064756808d25ca3acc17e82e91d1e1f44ad981df1d690ba69728eb31f6e3ecc75a82e91d5e0a741658b18849702b437d805b00121ab41258041048200ac33386a90eea4362125c6fb015a1ab40b48ebf106652c4aab81691d7e20cc33d81dd01d60234ab681df8a6645720eec1691d7e02b475d88331d7211b4760850907d6111c42d889901d61064756807d02be077476181e30b0647fa0b4cec102d20e840568ebb08e6035c284805908323ab4aa5886f10ea444c223844b07e216042c185871d7a3b0c754831d0a2e22743e84169815a3aec03f8eb501d211cc06b85090df61064756808d0d5a4574760954b10de444c223844b07e2160c9998ebc815b1bec056850f0e4d02b602d8009015a113475a8297053a3ac47578eb70082090401583fd07fe0d3424b875105121ddc1b540ad82d2) (q (ReplayFast.packedGroup 6 0x2a47598eab0726203a02cc043000e3aa400880cd001a386c0768ead03c2203c75b835f07be004c04180812905004e0038ea9002203b475681e101e23afc066800d1c36014c45387b30025010e00880bd01761b8201ac241002202ec1424021801a386c01a8011019a003470d8009011a035c0348369004100b6120928c800f00440068e1b000e03b475695a1065a001c01680431d6204e43b980588087004400380ed1d5a00b40318ebb0b323b0c0f180f11d7e13f4760863d001a386c2458f090086033402980650146115c5ad8c41135601fa051cb9518fa0e8403fc271114d0196008800701da3ab40788ebf005a018c75d8ec10c7a16647848ec300861604066800d1c36014c34585271d7a03d413982791649018e02188550022001c0788ebf005a16040068e1b08ea13ec349844a80b3010c42a8011000e03c475f802d0b0202ec0068e1b0272435c3458eaf26ae44ac2ca82391d7623ac94f40439d8200b4008800d1c36001c0218eb102721dcc3d980ed1d5a03c475f80cd016e0024245817101a64f1c7578eb921ae09041bd928c80871ecc0068e1b0532004400380ed1d5a03c475f80cd001a386c009cec1091605c40384007805a00440068e1b1d6a001c75d85991d823b0c8288ec1001a386c021848b00263afa021c02d000e3aec2cc8ec31d82003470d8eb500b23ac4067886f0026413c75f4013912a00b40038ebb0b323b0c7608eb500b23ac417b800d1c360a542c08011019a02ec02980ef1d5a078c31c80f51d7a186430a850b00c6174c76292710e3641e2003ceb500b23ac417b800d1c360a540168581000e1ecc42a90f710ae1a4c13e80130891001e0068e1b1d6a0164758829500220334004808d000e05540af859b00e1001e0068e1b1d6a01647588295005a160400880cd016e00241af8777000e3b0c2c98ec108f2034c03680711d5e00d40568245251a3ae2003c2f7001a386c14a80110a0e01940f18ead06d255840218147000e482440840658022033415540598012023402c955f02a9016601680110176054402c8ebb0b2a16749ab4059805a05440af8eb50022033405d800d1c3601643d994dd2ab50166016815102be3ad42c08011019a02ec0068e1b0012215475b88d107523fa407994551d5e3af4a6e810f0d16112c7ab85091d723b14a1c88290dc63aca016c009011a05740ab8011001a00b41b49584805b0024046815d02ae0044006802d1d6a03b4ac2403b8b6a1704677402d801a148c004808d02ae004418a817d01e5004600895b300b23aec01680dd0076146c0518ec28077016475d800d1c36004403f8eb1052a037401d8ea9005a0234030813a8077042c0328ebf00b23aec008807f1d620bdc0068e1b052a0024046815d02ae0d7c0af813f0f6643dc13d827f000a1a2ca6091ad1d7a00ec75c413f8216019475f80591d76003470d801100fe3ac414a95b301ae01c475c846707e61172085c0dd005a016475d8061001a386c008807f1d620a54046810b1d5204ee0f481431d85042e0328ebf005a016475d807f1d6200440068e1b0b323b04761848b0c6e033c437956281bb019475f802d00b23aec030801100fe3ac417b800d1c360a54ad9808d02163acc06e8eb9006a120409d87ca81bb042c759802d00b23aec030801100fe3ac417b800d1c3656cc029808d07e6037442c813b810a3af428a929681bb042c75980591d760184046929701ba00b402c8ebb001a386c008807f1d620a54ad9851d0a2a3b1475e80850276118434591b882771604008807f1d620bdcad9800d1c36014c01680591d76145475e80850fa2226c0328ebf0a363b0c8ed8ec08217019475f802d00b23aec008807f1d620bdc0068e1b052a56cc0298083278a4b6442c868b119e1edc06b8eb907e60374938935d1d7a3b1436a870281bb003470d801100fe3ac423380ce81af00d4240956880cb019402c8ebb00c2143c0b440af83c23ab2032c0651d8902b6004808d02be05541b68eb680cb016475d850f005a003470d801100fe3ac414a8064805b016475d8061002201fc758800d1c360a54ad9808d09ee00b495492971d6602b475f80af01ae3b148268eb9006a01a43d990f70d22201a056c0ad1d86016475d806106e5035e04680591d7601840578ec50a0a3af427b801100fe3ac4ad9800d1c360a5401692971d661a2cabf880720ca43dc3d98400815f02b476180591d76018483140ad80b23aec030808d09fa142c2818ebf1d8a3af41899108805b016475d8061001a386c008807f1d620a54004808d015a05540ab835f0b2a16647608ec309fa142c2818ebf1d8a3af41fd9109091e0c3475990e121ee1ecc7cc922b005a3ae41a28e85209902b602c8ebb001202341c0815d0b323b0c27e850b1d7e471c76240598012023402c80b1015e02b42c081570702057205ac35f001202340af813b22dd01660068e1b002256cc03f8eb105ee0a543498058815b02bc02e80b50a0202b475e40b5802201fc75882f7001a386c14a95b3055502b60568ebf001a386c0469109033a004403f8eb105ee003470d82952b664004762830d0d263acc403881121ee217c3d98449000e3e62057c01100fe3ac417b800d1c360a54ad980af0d1602d476282f300b102d60068e1b002201fc75882f7052a56cc0ce9000815f3aa4008807f1d62) (ReplayFast.packedGroup 6 0xa547bf4139804a0064135411d808201ea087c78b07665202085c3a50d09041e15a82ee81eb09a492a40ed8dde429a06ec0dd1cda03b431d8e6681db3ea414c8e6a81bb38cc14f82931cf218ec73a40af826202ba06bc70f2395034e629835a819f4bdc34240b584064512059c38723ed02c619e8387180902be1319254815b089c32740ab822e266a051c7d5014617242e78d8c8153545ca8c40a58c1248ea051c7d51b721f542e18d94810302045448a7b0b562a0a046c1f70a7102169c080851e2a05bc722408582d6059471a4081810222bc53a40818b82488a03fc0c5050d01de65c84811d3901c61038e071f4101b66f78df1039501a637884ab09ba4c1a032ce871e85018e211842f0afa304202cc3b90df24ff202bc3b90df2022c9ff4053884e15fc3a5868080871d143a482b500224f341d640358d862e02019c5af005b152c98a4021876a4eb2009c8330ffe1cba008c2b50dd9003e131813506b50036072809880171e24004c75716f5001e18991ea800b038c023809d0c06443a001c4f50bea41e2000c00906be003c75880071d520004008800321ae3abc8fc936e800700241af800f1d62001c754800d1c3600147568167000202cc00880cd1d6a03cc17c82f500063b147598ebb203e559434586a31d7a489c9b5945a8013001c754800d1c3600147568167000200440668009011a002c75a82f500063acc75d847b270a004c3d987c51d55002e0078eb10002001c754801100163acc8fc8eaf048201da005c00f1d62002c0038ea9001a386c0028ead02ce00440668009011a09240098eab222200cc75790fd05c20dd2009c3ab258a17dc0da400f800e3aa40068e1b000a3ab40b38011019a003c75791490f7a21d400082ff1d8a02dc7238ebf091a23c4914400f80020bdc75a82fb1d660bfc762801101760b84121870b0581002e00880bd0176002c2584005800200440768eb505ea3acc17c8ec505ee3ac405980071d52003470d80031d7600143d99291215d001600880ed1d6a000c75d800105ee3ac4abb860e8007000417a8eb305f23b1417b8eb12aaa40b2000c01100020014ac58002800b010c75a800d1c360a540028eb0800700040068043002203cc0108ebd1d5a004c75d80071d5202ec70d80351d62000c3d987db21ee003c2a080ab00ae3b12007d06524e21604345800f11a9008628285032b0d000e75680351d62001c754800d1c36059c021801101e63ad4016800100263aec0668069004210040018eb9209a396c345858129c241ac46a4035805a004405d955b000e3aa40068e1b02ce010c75a802d0022033405d808d29ba1ecc4098053006a3aca029c7bb104e1ecc42680431d6a00b400080131d760044066901f205a1a2c76283210592393c36786fe800b010c75a8001001a386c00282008087000400880bb011a03c496681071d7d00b600080b1000e3aa400880cd017a02ec0068e1b06be5554758802d01da3ab40b386e1101d00b6000835f2aaa3ac405880071d520044066800d1c363ad414a92a9101d004e28485072b0d001612080110176003470d8287000a0a8475a4005802202ec04680f1259a3afc76284fb0d4a3aea000c0011d620014005d555001a386c86c95a4800b000475880071d52004405d800d1c36023400281671d6e3ab41b790fd0f4500160038ea9001602bc00580710f76209c3d98855000e3aa40f28eab00023ac400280131d6a010c1bb837f00a63aec0168eaf00b23acc12482f124f5016600880cd278100b60088369017602dc0048241005a3ae40f5825a80a700441b480071d5207a476181e51d56003470d81410446125a021c011001601c43d98813000e3aa40f28eab00023ac400280131d6a033405d800d1c36002404680431d6600d43074043a58a088493e4035847a0a9a005c0011d6200140038ea9002203340068e1b00a6436c001803322063abc1af8034800b00240468083010a02047598ebd1d560eac2f281b48003001c7548011019a02ec0068e1b0012023402180011d5e08ec00587b30f72204c87b880304f60d7c75b800500b23ad41538eb300c60f4c1f08ead03c23b4447c81b701020292031c00d1c3602340008eaf0476004406680bb0086002c3d990f704f60d7c002881300b23ad41538eb304fa001c754806324fa4e540f28eaa800b001c75480011d5e08ec021800b0f6643dc13d8eb7002203340068e1b00a6059c05a8ead114e0f84002400b80023abc0068e1b0066010c0038ea900220334034806d02ce3ab424683688003001c0068e1b25520002002c0830102002c7598eab072609ea000c0430022033402c8eb500ca0f4c00087bb104e0c92000c043002203340068e1b00d201c4000800480cb016475a8043000e3aa4008800d1c36018c00281e903c23b0c756836900e21ecc3de90f710ea019475d94630239019600880071d520784756836903d23b0c0f28eab008602f405b800d1c360024111806500fe14a475c407f809e0fcc0158239048a09f42cb868b2359019600880071d5207847568369001a019470d40718022001c75481e11d5a0da4066800d1c3601c4032c48b1d81001602c8eb50086001c7548011019a02f40068e1b00a6229c42c90db185a1ecc40580050b0201c413e846708861a2c2318eba80c7001c7548011019a003470d80830102))) (q (ReplayFast.packedGroup 6 0x107413285eb16621b0c64f45eb8bd60e3485d812f249e1dac29285ff04ca172c307875f216e23b445286c1195230a40ff93968c1f1b046114525825e493c02785eb071a42e43a483430e9e179c3078613080e42e43a49261071a42ec20e85ff084632a43008bbd193e33142928ad11f8e172c3a9808b1be64cb2309c02b088a184602e818e8c1f04bc92785e7009e456a2f5c5e70bd604bc927838d217642e43a7834312a2013c0158423197a163c64e874924c21b0465f45eb871a42ec85c874f12a21d249308cbf0b1e32742f593710d8232f22f5c38d21762544097924f21721d3c2c78c9d0bd60d0c015915b24a232f22f5c5ff04d2098c0278047194e32f45dd8601081a2b3c0458efc8b1f04b4586841d0b1d179e1a090b88ba7045ca9c45c78ede0e7c2d245bf8ede0f2439387290f3a0f2c8b944e389c62ffc2d78bf4837f06fc76e459d8daa3faa0dfc1bf038606e476a459b83b606640da4599a3c6543a28bc5e70a2e36822cbc4ab2861164e3aa87571b51028e8e892da8103028c04045918a9e33c2005c3b30015163e811948a8b1b1d442c4c5650ac600aa248c74b0921161e2d785c1170115ee2bd90608b0b47d424d458389e648ca2b6c0c70981154633682b30dd114e60d58565022114b60fa921a8a570f9c11280068a5314a455686b5155114a635c86c3160512be257905e8a4f15742d1451f8e8a1ba228ec0412431146625e831c8a2b145428c8a490b5e291228cc5b10b9231ba28aca4318ae16f4631451183f20552286c243212107ce0f981da8a13076c2fb8f2c83e717dc0f945038b0233d46ab85b714d9099e133825f083d071e3fd81c68a0333d45418d450b9a36e227fc7490e9a1aaa27ec4fd1b061be460c44fd8dee1bd45f741a5834a30643798de2854f153c0cb82a689f716cc2a786090b190a0e14183d689df081427744f9840e13de0cb843e89df170c85844e5a6ce53aa238d4d902df4bd4a75400b8a9a065c3c5800b133618e40b7443f906a53621cfc76f07e611c422f4345840a173c0cb90cf0fee1fcc4748823216e1ce41cf43218b824c1217ad4a1113e4e0a107c0e70f99078e1a2802b0cda4cea0cdcae90d7a2a7207bc0872499036619c875f105a2114421836306ca0f5c1ea8dd701b20bdc3f188270641020e19c902513124bcc47388ef02c2078c07b8dd7106e212c3ef902129b20f54400808305ea06e40cd80d9087e182c10744dd83de467a264c5a120be54f2133c2670d0112c63a6874b02a60442257cd652761099e1d282670d11125e0cb854d092b42b4a6c44938b4e36842d2430f861e0e62248c1110e75088e80b88a10eae102c29285bf044619140e1932a8917398c84d81ac890b081c98c447daa3e1bbcab9447b94ce1bbc5354479941a2b541048ae488ef191485f937c88e71c2c8cc44718c5e4a82084c1092acd01a6304852500d10d86077836088db1bcc8a7446b899a12ba22ec5410159116e17290c4889b191c552444b865e0baa224c76f2a4107ce0f990de888f0394277444580b64efa220c75711ad10f63c48ff888330d1c67244018dea22121fec75324c90fee1da944480ab01543ee43f19c5244321f4d37905ad0bce17985c687b31b049ef43a98de240da0e6c0e1039902362f5808c874f012c86443998e8e3dd203bc077197211e4238846b1d2d01de03b8399090a11f474d4399a01a122c74a407780ee403a1cbc7450e9a05421c9c6b51abd0e063a0839e86ff15243a593b90add0df632986590f3d0dee470882329b10dde199951283c3422c752411b8c5647f206dc54b0eba170485b940d11ce2394476887911062294a9c93930b1e154431f803903c2058408d80db0fae461a079c073012603ca1bac4a3235a1282096c12d085215fa1b9c33921690db63ab899a86d7065c4cb4369880e2e5a055c75701550d86289800686bf045c7f99538865b10442a58117265101de03b9018864f0e1c586812b0ed50c963168862863b032c315871f10c50c461dc808b20620b7a183c7711b2d0c0e3aa87571a650bfe1328c1685f71be4a9242f9884a1a02179c2f30b7229c2179c2f30b7a172469642f394be16bc53042cd932a26346988a750b76363211ec23d059a3b3a174c5a501fe2d02086c383061e0432155c38f05550b560cb83b30406433c4bd94d885570d543a48780854f12ac4ad86d6853b065ca6c428d8a9e133c26b85d721564e4a0e2c891111623dc45081c50c810a1619e8d0c8507430c1b142819aee47da13fc6290fcd09f63c5833911b109ee2da8ea484f316ac01642778ca61d843a14273884a1a2212dc25b15620ebc557425b876a0ec4565424b87720ecc5e1424980c233da111c75724d10806100822316d108f604382cd1e820b547a5423ba416117211cc01b004a04da113c30f23a5088e970820108162d72108c131024a1cea106c04d2389080676992e083f71e2ca3e41f7985642da0f5c5f5099213d20efc38d06a907762d390450935072e64e8209191906760f7823301760f420bec105279d05ee310864f0a1e16820b8c3a5175d05be1d987fb219d05ae08081ae82d301149f84151a41611820a3c26500c7018c06741458aca158c81f4143a0421ec41ec414180520afc162830d13b904fe25c86ea827704ec09f8e5705223e1209fc29b051e395209dcf811ca6) (q (ReplayFast.packedGroup 6 0x16c10f89f30cf643c4164937913fa075c13a8eef005e39da1edc61d0b8a0da4347812900c2017402d89e30b4217f40c5895103fe181c030805b07b6212445294330c850f6e0ff83db0cb11a3e3af868f03fe087c4a885c1216e23b445286718c8a148c338468f8252017402d818a8cf704a40dc83910ad21964030805d00b6062c0ff821f12a227cc7fa8f4d0b1622a432043698c3a19ec34d85c50cce4094473887900c2016c3478369093d1a3e05f80b700c2017402d86a28cf719ec2e286910d1e1a82351cedf03151a3e32c805f0ce214fc29b8951046e25242e082070d1d1a8630e867b00c2016c4e5853709411a4630e894100c2016c33d8933269a1ad449d467b8372196433d83b70722250449693790d7a24f233dc569099619a411b89510b8a06e402e805b0d22062c0898353072219ec35189fd0b821a82351d3b516cd19ee030805b1282255c33d46a1a6b2196234dd37913f91a462e281b90722132c2b4806100be017402d86710a7e254411b818b02260d4c24f8b670d06101c9d8867b13c64eac4ac85ab0d1f09d47c4467b8b824bbc9be467180c2016c25046378b5e1eb431b45c58b8a19a6030805b14a918761c881b88b8b171402e805b0316044c30e89710c7b016c02e812f0315187631e8951037216ac93b887f11da3a9430e463d8b8a19644a8805d00b650a4303818b2682044c4bf812f12e217044b39383025224ba2e2c95100c201740ff85c512e650a49d88e2d0c0e25c49a0897f281a1d6c79589788b8b06e40ff89510b8a18761c8897e8b8b018402d827b0b6a239c4768879114a2a344ba85f3279625c2116d42d25d907a6030805d248d06e6116806100b6127c3c1867103d224ac11681b91236109c49186b526f22492283c3af29b107a633480bf016e1a842e241b98ce208b43c1865900c2017402d81b9125607a42f38191022604a40ff8941076e141c2a6854b13da278c30e85a08a0f0f5c030805b108a21e44ab857283d31e0c0dc86711256017402d81e90252063a0f4c783037219c449582370b8906e6338865903d219ec4a88569017e017c02e805b003e005c31e891d0b5e3a9428388e711de20dc43c884b0d1e04dc4868f79076e24540d683d52a7206e472694d91ed2234c79c468f8bfa2542283c5af1d4a23bc425850707ae044c1d78f79122919ee0f489510cd3016c02e8191045a018402d864d0941141e2d78ea511ce21e4a9c41e98cd2170431a86590d2219ec0f485070c361a3c85b88ef10961a6c0948f79130a0ebc1eb469b8ce21964030805f00ba016c11b89371e763e447c38e59076e242489d45078b82018402e85a10bce181c089931083d319ec34885c10c6a196433880bf016e018402f805d00b6241411a89131e763e447c38e590ebe4094a0688ef0a0e07a44258c2d07b519ee34885c10cb219c40ff82070d36171448689130ebe409447388790d46044c7bc8915075e020c33d46a38ce24c14a03891e8d37017402d891d126e04a40c446918b82030405f8ea50a96239c43c857102263de41e8468f8c36503233dd08d216e239c43c9407123e1e24365948109ae180c48c46718ce219ea345d40713d919c605f80b702be4a92116c22d0ce119ee02e805b00c919c602e805b0d35171602e805b032108b6338878327ae196405f80b70b8a245c116860103fe00c495785c90cf625bc3458b13076a2622345c40726e2180c345467b80623cc433d83b512ba4f8c8fb826513661ad44d7467b8062018402f83d7108e23a468090b70eb626ca2e2c0bf016e1a4434786910d3a07fc32c878327ae00c410f867b258626942e283b713ed1a4634e81ff0f064f5c018865912de1a8c10f92c3076e1a444c446a3817e02dc350c2330d3f04a42f3469d825e179a338c6690ce11a3e83b82328ce300c402e805b0ce226bc347869b8322019448b468f8f064f5c018896f0cb202fc05b805d00b607fc34d8917045a021409989170ebe4abc2e4868f216e5354477469b80ba016c0c78129006225bc0ff805d00b6063c097878327ae1d7c32c92c3046e0edc347869122751a3e18a8031128e1a3c18c826512b91a66a0389a68d2b017402d81891fc2245a338c0310ce21a549578e2d134a25bc06080bf07a21a6c09e86988d3702fc06083d10f064f5c02e8f4f0b7a1a6685d89168d2b1e0c9eb8023002e15a421b8fff13521a4631e85c58d2217142dc89cc8d2326942d789a28d1f017c02d8bf08d17270477289a28cf7017402f839900c2188c92246698ee2499a333c06100b61704250853f12a1196632c899f0ece1dfa32cd379128918f631192a28c77018402f86650e364f0a31bc5af2725188614d8e768c371d743af89728c330ec41d98abc8c2f08941f346158c2a185c6f086c51ac1185e35f86b91ab918565b18b9f0d6e2e8a308cb99174a2e1c5b18b9100d22dba2f5c74d0e921d3c357899d1e3d163e097838d0b1e179e02d86108b1f04bc92790b90e9e15fc02785ff071a0d0c2fc87490bce163c01584230bd5184e1d883b31565183e6ad92df17b10c3637386ed061a537a2f5c04f04d64e5c36d822506c231343ce45258bf242e43a7948b071a42ec09790b90e92498492783430e9e179c027852504ca184c20e85eb198a2cf43628ca48bd70e3485d812f249e179c85c874f0e920d0c02785250c26) (ReplayFast.packedGroup 6 0x1ac202fc1e900a2008c00f866912a209ec47388790b6a018402d891b12ae4e4a028c023003e19a44a8823503d209ec47688a511ce21e42da805100be03044ba89710bee075a060c05d027a3d3c2b480c080bf254405f80b70c0217cc1178939040a3cf4869405184f623b445288e5110616d401783d30c12153c869909301b624bc30089708047007c2c0823503d219a44a880c3017e0174495897f0b6e04f401189ed0c663d6a011c951125616dc2f985f713b2047c4a0401f803e278c0f4892b0cd22544716940713b227b401189410ba613bc4c54023803e08d44bf8603004621dc415937913fa1d8c01783bf29d2262a011c01f139607a4495866912a2278c71689d90b860594203841113f24cc44fe80c30046501c26089cb1c5a276434091e30372280200fc23503d219a44a8806100ba016c00f891d122638b43b794070ebe246c48f87c1204a239c43c86cb080e014430189190822248c1bf85a9093a181c291908c80a338b448d9407123e254443c832108ce1f043658039111620dc2a689130ebe1d4c48686050ba6132c48a83390766043c0cb827d0cee52841d192390c161b4406f401f83d219a44a8802f017e02dc02e805b003e005c2e7839900a217fc3008e2d013608bc0d789db126e0efc1028985068a065c70e81631e6d014633489510b9e0e6411a802f0186017c02e805b0046179c30184c100a225cc30d89db137a273481e877d11ce23b4089816d10f2229404281ff0d960f9432284cd1d4101462f3866912a208d4028937917d101462e7903d11da2294028802f03fe0754320860707160f841ab405180a24de435e89d480a3014435e937913cd014681e88e710f223943af85cf0ea600bc3c483210a9a1b2c08983bf105621e430180bf003e06d40ed805102c21ea413e833713024974208898682c3101c328816104ea18ec2088f2b175e25da31dc9c30c764cc495689c68bcf19a44a885cf03d202fc05b805d00b6007c00b822f026e38f21ccc1e90cd202fc05b85f7073208bc0444399817e02dc02e805b0bee08bc03241e9805e0e3434e869f0cd2018402e805b0322179c0ff81130cce0e642d0860703d227644a094070ba627b44c58197219e2224a5041e98cd200bc1c6869d0cce0e640f4805d0bce044c02d819103fe1a7c4a885c112e224d4a0385d30c0a273c4c184cb219e487432c4667805e0e3402f805b1f8a0a64748465980c2016c81285c10d86274c9a689ba8c87182431e439993e61f0a1c5c06100ba264a0f4c02f00be01741c5839903d118f61d9836a8c3b0ecc24b434587660d122e9c3bf005d02262b4808882c3017c02d873d0e7e15c41b3816102c63952138c33904e20d8a2e2c13706b5022602f805d00b638f41a9813b1c860224720456987be00ba060c05d00b6030472443db822e3c4a1c8c54b08810da6017805d00b608a40c84235878200ba0dcc65100c2017ca0389f513da181c2a684ab1ada1bec7ec416593b20594365868b13c505964f99392823f017400f801702be04f408b81371e2d030602f805d1e8a3d32017c11f005e08d405f894d06d2059406083530371059602f805b1e4d03060178369046a02fc4a680c100ba016c0b28e3c86d31964060820912a2080c2fe8669258508d6060811f0062196402f805b046a464c397864d26ea080c2fe893085374dd40e18e22846b030408f802f0cb202fc05b805f00b6254411a820926e903069a0811f005e030449186c312550306017811f053641ec49580c104ca4ed435e8924818300bc0dc811f053641ec1ca83c7122a24ac3a98659018202dc488833506325424379944712510a6e14d802f123a19644a881b9023e017c02d934112560e5413d83c711de245442583af1b160f54488831504ca397a14dc02f0cd2245a11bc09d03b5075e2e9892e823f047c01780310cb202fc05b806100ba016c9bc9341136624944fe84a10cd2148c4a882350412173c0b686451146259c47489d51d4a38b44ef416580ba016c7888e3f02ca38ba08fc11f2682256208fc6b50eb600bc030805b023e239c85b8c4b093e199c33489510b9e248c213891a823f00c443c811f128e018402d849e823f1ad4017890f1896254c213894b080e15a408f86690bf648b208fc5c9005e02fc05b805d00b6254411a816d26f9022602f805b05360a3c73b402f83720e1c0dc8031005e02241c889b6811300c401789470d7a4de44d9406b8d8626ba01bc78911b900be0dc802f03ae0f6c11b875306a6099405b80c1066a057c018865900c2017c02d8017269a014c4dd809d1296258437c8e231c620ed418c80370112022c08f87d90f7201ac6f49040846f00bc0dc823706d20f6e01781b9072217141ed89d88b8b00bc1ed89d30d86252a1edc0bf016e18f42fc860104650da6030805b264d08de1c889d883af19640eb802f06d224d402f805b129619a44a88237040e3c9a1b4c1d7017e02dc02e805b025e062c2fc823283af180430e802f00c2017c4ec894b02520d6c35e92f913a900be1b485fd06d204a42e2802f0ebe017402d89510b8242dc47688a503ae062a10fc6b526f225520ebc1ff0ce100be30e802f062a15a432c8959063225ac030805f00b6008c00b8e5f0942127c1328537087100be30e83690b8a017402d812907b6062c3478959036e15a40af803100be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cfc30387110782022436193e705862d8425586550bae3f9c44682a5174e0e2e19c875f1195079633294f329ee169c0f284c086ff0d140ea43698d6a34d21a2c615053f1b0c35a8b5e83ab0c0c6a48d3303aa356c14f8d590e220f04621833927ce183a14fc4ab0de215346ae80890cae1d6c14f86fb0782310c19c88ab117e1b7415293e717b10a7e25586f101121b5c46183c111960ce462141d58e160f040ea876d0cca4cfca7994870b4e0f0c0f2c029285d07566ae81cb8396356202ec1b50606022402e8d491a5e353c4b48cd30dea0ebc46e88e910f600cc69d86b51a9627446a385c103ed01760da81d500ba079411acb891a7107961f481e4843f4c045ef41e58606087c2a68089075e07946b182351ac109ee32a84ab0a9a10442cb802d088221f41cd93d0846b195425586f5225e4d1c449839b0d1a40da0f2c6f50112067c1c9405d83aa1bd40da83030112079469c8ccf075e1e4c41f86b51a6a4cfca798efb0c0e1294151805d0e820e720f2c70b03ca1db433294f30b4e0584a8041e583aa079410fccdd03d31ad466c41e588221c2c37a81b5060602241d787270a46075c25290e483af005c3858727288e473c43141d5836a0c0c0448d331aba335c2a683af03aa356c37884ab112640ec303933f1ab21d6c32b91a7274907566ae81cb02c635620e5c6bd16b906e600b8771239e1e720dacc9f194a1ad41f48ca0833f1954255854d08220ebc9768893254e1dec8d34165804a34f20b1d5030b4e53ca0b0c7471b42145c8f6411fa1fe347a07dc3b1075e2f1205fc34b029a14e2044d341002e1e1c04480bf05ae357a05fc7870112358c35e8b608113022432f811f017e1c2c4f8939f24d9022608f80bf01121e1c3c5878902c2058c0b286290c5a4a3c2fa85e30bc210c41e38dfb1c26383c8e483ed1bf203ec0f2819f0fe2219423584b31c2a13542268df282db34e44c88d5c82cb058408f80bf02ca4a3c786933f24e21c2c431416582c602fc044806b078e1c2c239879d10c60f2c3a492710bca385c8e483ad1c2237e480f858b1c121a4c6a0416382c2047c05f80890f0e1e242fa843102c618a42f0928f078e384c70783ed0e1653cc3758e1924fe407c2828e111c1212d48b291a282c7058408f80bf011201ac0b1928f0aba1dbc786919924e24d741ff8b4882c702241e3806b023e02fc2fa84310f161e24385879d10c61d1493885e51bee383c70b8e19287a38446fd850b203e0fac07c81e71c12468c8b4819e82c317c405f411f8be602fa06dc017222d030e30f879c817f005c3c487871a9a036c0618d47017e334c044878d0f1e511c9a085bf062a353c69d85b527160ff206dc7890f0e1c2c6a640c381861e5c04483c9002e036c04483cb0196037e2a2872681b71e243c38d4d0112030c3a285df017e02f419a9386818702241e480170f121e1c6a680890e161e741e5923f0e4d03063359486817f0efc04440b78a06140204dd33f194102263c58089191a1e1c651878919364d04652809b0eda328435e8b308137005c08d83c52132511a044c78b0f12326c2fb878b0f12326c04485f1193902263c58acd040e18d40448ca50f12326c04d8c21016e17cc67340b78f160224652878f1311026e05b8387013502de3c58acd040e18d40448ca507a6292c11885cf1c0d026e3c58acd040e18d41e9878f1c0608c41eb878b011232943c48c9b108e23a413d827f193102263f487890f16326c04485f3192d02263c58789193617dc3c58a4b01120f4c0e58acd0462045c7018df506a637f45989337053e379a044c78b0f1217c464d40858c52168a035c71b267901861db899680bf33641148a6880bb1e2481c405b802e04c4632403181fe055a017cce302ad005e0178017071e00c2028c46f1f9900c63c180168047152c1b6401f84ca4c7a00bc0171896008c4a8801712b2007c0178031070a0e344a1890f207a239c4768879114a2544291806100b6127c20380511296109c10f895280a3173c02e805b26fa19140ff816c8063005c00f89590046254429180bf016e018402e805b0062243c2e7849f00ca02147438407045e044c0998477129500c6291869d12961704030805d00b6127c0c78191080e044c0ff864a8047005c00f853f1895007e02d80610942312c00bc01f27ae007c0118031046a25bc00b92af0b924094473887900a2254495780310bfa4b0c85285f1134d0146011801f002e4abc2e48031046a25bc81288ed114a00c402e805b0182269495186070c8207fc0448e86802f008c018801f046a25bc3a985f912a240f44738017162617cc2ff8601134e2684961878905f5005e028802f016e005c30085ff013609946e24051803e00c40354023803e245c0618051003e00bc02e805b12a2008c02f89f304f64abc473854b10f215c4089838d031d017e00f94250046014400f802f0062017c4a889a9005e0e3481288e710f21d7c957803101b60c8434c40dba55e044c34a81ff281a181c1c5835680a3007c0288e2d2849014600f8051122e030e017838d06d10146028802280bf0f044b7405192a2007c13d88e7111600c4017838d0d3e149496194230be6269a011c917003f19a44a881e9003e008c2da875d04f6239c476888b114a014402f85ff0c0217cc48c890d123e1e2430484df203a2a3484681bd099e) (ReplayFast.packedGroup 6 0xe2e0448d5d1a4a335c6a88ae701ee081c1c58d3f08e6356c3789377280a3e821c5c75d040e0ebc1c58d5b0de2043a1c5c381071317840eb43818e161e743b8837d9312310a16bc5f1001108ee37a86ef1a5108b60198cd0838f34a46b180331a8507162fb8008838302245ee8bd3174e19542a5833925b904561b8949081db08b433986790881017619e823a801300249c8805d1a66005c5aa82d70d7234d204dc60905e901760e081c500120174181800b08ee0e241f4809b19a62b8c6a38d4b16b230fc10384e4816309d4141409b893a026c66c86b9167d026e04d8d53188a13e4574409b8a9a0224329809b032e02c462084ef0fd22902058c3390ec646c4a6c409b81122a7456083390ec6454ca75400b802e327c59882d70d723282004c01700ba0c0c04480090136002c6978c971a662f4423586f70bf634c447b88910c062b7ca118d2d08924e3c29e83330e561bec3858d37054a03b2005c00900ba002c00b85fb251e11249c7853d06661cba005c09b00120174181808901620704309800b1a92353c5ea86f711ba23a41e09025187d002e0e081c506060174004809b0162153430980890782002c6ae8bdf15da355c624819709de0ce453681151ac6195415291ef07461bec41c883d119622443ac94ab0bb1045600b838d0e1627740ff81df06ae04ac0918b0d01b6090ca1e400b8782184c00581c7022907fe3a68341212250f20e3c54d038e12cc23741c789660e6208ac54d0c26022455986f707822374a138ac10cea0e2a005c61317b22b9c6a8800b0de612cc6ad400b8782310c3af8339136226b42a684cb0112002ca139037023204541f7837d07d23562058c089193e32945dc86f70c062b341dc83c118421d7ca40409b801201741818603072607fc04d8d371a5e325c6998d3915be1bbc235839d0e6e043a04dc05d001207fc1c98603065e0c0c044809b038e35246a78ae31a9a0ecc37780b11a8e23dc45286b51a961c4499f94b30e5507fe00b85fb251e11249c7853d0db5071e0ff8aed038e17ec53684ef1aad07fe0ff830307010e761e083988727005c197870b0e5614f4297938e870302c42a683c109660e041c981c707321bbc23d84ef1aa90e6604488dd0c7a181c35a933f188a357c32a838a872702241f68aeb06721d7c32a937a87030ecc1b4c6b507d22ba20ffcae70bf635442778a67038f0e3400b832f272e0f14112938f148e14bc39541bd8cae4c5a04dc05d00120c0c64d8ca5013617ec673409b993e026c37784b31945026e652854d016232743018acd193e02240de809b015607fc9318a4a837b005c0588c9d0c062b3404481bd193212cc224938f01764a1c04a82c704863712058c53b0db5002602e8303011200246978c971a6634e4667846b01622f4437b860315be0da406cc8e11046065c99f860707020182058c0091a6601741cc801700ba002464b8ccf0c062b7c1c985fb251e112469c8d310b6a258c6978197059211ac18180890f2623140e387fd01b2493461d8087079e12cc49f82ed253a02c21c9cd3908d634cc18185fb1a62081c1c983998dde12cc69b439381124c64303836b8d6a4cfc69a41c18c06017207bd2cf1aa100260e281c100ba0fac181808908ee12cc0048d4f19a6351c2338d4d0b82081c37793190c0e1ad499f8d4a801311dc181800917e603dc37793bd08f903de94784490ede258c2a68603011203dc576819700c223841cc860710461c44a6c89e1189103de947844912c6153404485c1277a2b9432a88dd06d60e2c3038bf9267e2782004c60300121bbc6aa8aeb1ac6336c0cb82f50c0e4cfc1c940098a9a11dc3018089001233745768d57032e3e84a1388e10f26148c20390a90ffa17741ce924c801311dc301808901ee2b540cb8009096b181c99f81e881ef15343018089284e23dc20388a50d6a03dc29184b506d63e843039440896b2b9457494a50c7d03de04487930ffa212c47090a90c0612d40cb836b0bba181c252933f09ea03dc6a944b595d21c4486644b38e16075c273872687d735246ae8cd71aa217041f5860315ce065c277820705ea299c3038609267e34fc4c48c4305030e1c140446f8dee1bbc5ee43278a76497a167c6652671070602e8303193e329464681c117720ed437b81c519ce32743018acd040e026a0e2c5fb00b902ae2e480aa8383326c2fd8ce7193a005c301846f159a081c0e08a4b01361bbc651870b0aa2277419389891841026e04493190c0e1ad404d41c1840e4e2408b875b12ce3284a528640837b18240e09305218e21dc0de82ce838307040e294a0893b2b9c6a884ef0fd2299a23bc3af0766180c56a446f8c065512235c3b30c062b7a233c60315c50fb63018ac087d70ecc3018ae6873b021c25284f4812f025c177439981121e7430186070c7a2bb21bfc33926410b0e00b8625247e4f2210fc30b28a605848a3405da6820172060c6eb018250f202ec05d1a4a075669586c316a506d6a2381b90e4d01762188303036a01740ea837f0eda1c4499f83c107860794a64821f1a9a30fc19c93e725be2f5210fc01707860f1499f86070e220f04044821f1a6e34e461d84ab0caa0ce43af92010a9e34b4224938f21324b7c5e8925901ca371487a82ec843f4cfc30387110a9a0b0c6b184ab0bae223c9f388bf043d0b0e2a684110786)) (q (ReplayFast.packedGroup 6 0xe4e00b89d68703005c20f437d802e458a181c01725690bd600b909c859f005c49f422d802e48d20fbc017245d07a600b91ce83cb005c84c41e1802e23d20edc017207d032e00b80ca838b005c298402b802e00aa061c017204502ae00b902680b31c2c15a846a8087010c02c80ab01860714259847c838b030c6ab860315da0c0c04480f7876e4fe2061c0c301ed02ae02c80090086180c055876f060602240ed81c51aae2bb410381e117be1bdca9288452561078610383b700120cfc18180890966358c377879326324fd430382a32a661e720e2c009008602ac02c860303b60c0c0f081c503ca1bdc5598bd7040e0f1c4c48ba683cb022446e88c511d2228481286b503ee181c0f29383078e2b020f2c3c71881078600486030bea076c1818089096607841db81e510f2231437781e91a9a081c852930508f6044c7bc83871312311a0f2c0170792112445088e7204a1ad40fb86070c624e0c065893f1aa614f4388872a83c3180c1b440598086016407b84670187170409f4059808602ac00483030112030c0f081e5073a071446e8793118a23a43fe88a1045a2f7c6ab8d2b02da2bb402c83fb2856509c9c184a5032a15249898d4e845b1ad481281f70c0e18a41f79427078e30fa0fbd33f078e31120f2c017067e0f2422486050c5215748cc93e10796032c9a4893f0bde0eaca8d82ec83c300240edcd5d1aa22b9c1db820706f9030e00b8043001202ac06181990e1616fa061c017089200241e483cb019624fc04982ed018627bc09481c78756076a061c01700120f2c224893f0792032c04982ed015e01ec1e3843106120e547ff8d810401023638585df056a1d343a286eb075a02343ce40ab818602ac021928f00120c0c30181c71a8a2b841db83930dde12cc6a141c7815600242fa80430c060cfc061928f060602240e38d5715da353c10383b70c124c6417a86f70dde06545ef89fb1ac5071e021928f001202ac2fa80c30606071c45181e107261bbc0f281e9040e2a342598d4c83d312cc6aa41e58c0612cc57541e18c0607da0eac2071519030e05580430c0617d416740ab8156010c94780c307d63512061c1d5005a21fc4768ea508cd02ae021928f1aba354469f8d25060602240e388a301562b9c1db82072706237430386f10702356a055c1c7111a02ac533875d0a9641dc2fb8c431a92529c30485d7099a4232055c20906be078457386090bee3522021d3410012010c66b8cdd0bfa2b542fd8ccd0156293c0568cd1045a1ad443b8cd921521db4388933f0792030c30383c719a64c1c0f28cda815702ac66889d103d102ae35a8cd9267e181c1e388f3184d010e2fe80ab00860024181839908cd11ae060879c88cf0fa430a43998bf60e64056808903ee23740e383eb8d862d5a1ccc23b073a1c2c2f882b50bbe03043a2879c8727022446288dd11ce071c81283c7187907de1db8368815717ec02185fd060602240558a6d141a29741db86f511ba071c53089d1023f1ad453440ab80860e4c05586f5047634ac56e870b06be047a055c303011223dc46e887f11d202ac0b68aed022e15cc2a685f11a9d02ae04485c903ee5204208873701562b721c9c3b706d22bb2021c0091aba17f457383b70726299c00b8d5d00120c0c044833f0bf634940568d3f038e223446e86f90de22f646ad85f10e160ad46a4872901823bac02191fd127d02b600b84490c460f241e58a59015a032a1c9c3b70b92080c1bec3c706f90dae33594d0864b45b45b0431d81b6177a16bc60903c10b3e9478d5d19ae34fc6a88ae71a92081c54688a3038f1d742d79240838b550456a83b91789070637a93f880170c642364009a68200242fa800a827f1b0c5ad405d802e1c2c25c813f07d600cc19282af127e42cc18e40338e1612e409f830b28a5002e0058009006634cc68e8d390dea17dc56f83b30be20174314836a80bb34e469880890d6234b2019c00900ba07141c980330aba1dbc314933f078a122c0e385ee80670b5c1c981c500ba002c18180330c26070458d8613251e0c0c0448d5d1a4a2b9c69f8d5b17b2152c15280ab1336015c533811304aa493a019c32f08ce00cc1cc8d2b1ac60b3c43e88b31e161b6c62c825522a90e6611d8398806702241d98aed15ba2b8457583c10a9600cc3ae8655158221dc19c87a888cf02246ae8d2515ce34fc6ad83b30de22f8a1c9c1c500ba10c4005800906061c2c23985f1251e0e4c1c48613073a119c1cc8d2b02da2f7c576808b1e0d119e7a8809f01c61caa1ccc08911ba1ad443d83e907310e4e23980891aba34946a88ae71a7e0ecc1c48bd907171be435843898e164f9a0e3d3e51e1907061e0823b0112237443d81c1038e196c1c943458762520202ec00b00120c0c0e282d7071601741c48629267e0d121c4c23b01120fb446288a111ba21ec94782cf0d6a0e6499f8607045a0e241f7c41107de496a116c22d19990fbe9c18adc87db0ebc1d98ad480bb0c0c004800b038a0b5c1c58473251e0fac02e438981122374976887b0e6e5204167405d88e61c2c044838901f60e7402e88dc87d7005c06480bd018e14621cec6f72a85017643d805d059f34ac6a282791aad017643d88e9204a1ad41c9877100ba0b3c1cccd271aa609e46a043939872310413c8c3c87131c2c1c4879d0a3e0abc71587d30e4d) (q (ReplayFast.packedGroup 6 0x18041e085ff189202243aa8ca51a9e2bb469586f502c635841d98197078a53640d8883b107a22fc44880cc82c7058c11a40cd9a9e44d46a28551019a34ac37a832f059226d44dc83d30ca60e246b18d050956295c36e8f710bb60bf437e860d064504fe05283bf027e0da4004861f014a04fc1b48009065e17fca23823a86d302941e080a50bb20da41bd8753001217cc64d8d47187e07ec473903d0b1e298a1bdc369001218042f98ae286d302941e08368846b0cbc11a4369814a0fb42ec813f0012163c30083690c2611341f685d9096a065c3a9808906f5136e1528f6e89ab1c2c3b785550f3a451c06044b58ebe0024052858f0c0202242cb9480889b1d4c0448ac1188229042e782052632181c35a933f188908d63b68711267e08d492c83c30a92113426a4369814a00241c485d907da12d41b4875f0b1e136c197876f0aa2155405d95b505da039436d44db816e043a1b4c0090c020da409f44b5801202942c786010ea62b046208a410b9e495c27443ed814a0f0461085d9193a179c566875f014a0024044858f1496173c102903d290223b41dc88a51772495c32243dd854a4d8a1cec1970a9e182a09fcc9f027e17646a88791014a00242c785d30be617fc53386010b1a352469285bf15ce065c47388ed040a1fd4452864509b6072209fcc9f014a00242c785d30ebe1764300858d021e2b9a06cc4ab0a9e065c9ea85dc814b02941ce80d91aba1d5466e8009011217e43008d5701ee2bb2052c0a501b229b46ae8009027e1bbc37a8d63096634aa09fc7550c022bb465283ed01122384411812f266a17cc624829d1a9d036629880d9027e0e7600485f90bfe17cc25a839d07ba08ea25ac0090be617fc2fc8d250df21bc45ec8d5b07bb02343b78058827f0f742ec8753001202243008369076e04fa1eec5d91aa21d4c00480890c0203dc5734235a67e181c31e411f8b6a0b5a06cc009023e335c1ee8235023e323400480d907da1d4c04488e1104617cc6698197191a002409783ed266a5364613411f8012036411a85d907da047c25a800889f3065c26f44b5825e4cd42f985ff096a1bd46908d23192a13e461c44b58ea6022409fd3f9027d047e00480d9046a17641f68d51193e081c004812f0be635240cb9335087e310a06cc23500120fb40528a671496293c3a980890bfe17cc52e8a630dea036408f43ed8c020fb211ac235001218041b442a1870e162a11ac0090c022b9a052c0090bbe176411a82a11aba33746ab82030eaa022419f80a50ede15549f08651096a2f7c37b8bfc896b0edc3aa80890be617fc6a78d2b00b208ec3078d62814b355c1018755011212d46a28d57011a17cc2ff8d631a9e34ac25580a485430a8429843dd8dea17fc66642a1846a17642ef800904060edc15083dd0ede18d430d86ef0dea17cc2ff80591a510f761db85f30bfe0f72150c5df076e080c11a87530bb2057c0448d510b1a0a8418a863b17b2511c6ad86f3228918ee1db833f0ea6002404485f30bfe352469282d71a7e15549f094470ca2356c378860f89561e4c89782a327e912d65ef86f7283a2d8a11ac5df046a35743aa8ca519ba06dc1f68009011217cc2ff8d4f1a561bd406c8614846b1d4c2ef81b707da17640048089046a183c31d8bc519aa1bdc10285cf096918ee10186358c36187e2ff839c8c371d4c04491448c1f08d43a985df036e0fb42ec8009011217fc3078cd5199a08142e786f5096b12d498c460f801217fc2f982350ea6177c0db83ed0bb2022410183dd0c1e08ec8a2460f88921dbc385879d03fa178e167944687bb080c0af80b70c1e1bd46918d1f05ae348211ac5df036e0fb40af85d90462335c6a8858d0406178c621823517b20a8418c8b5c854344ec1ee875b0c0e4cfc6ac4235867a327c0db815f0012003c2f98b5d00f635240cb823508920f3c0d882cf1c960a847b0460f8eaa022405a460b92b64c022f3c6010011178e66b8d5d1aa208244c445df80121804576836915cd087e10f80c08bb317e400444ad832e12b22e9c3c1188516fe004903d0bf235422cbcaed141a173c572458d9aba4f646a8458b825e1daa2c4c55b0ab2098c12e802a87db55141f68c8c89b302ec82b44d5ab6a0bb2268c62f0195133626a84d909a2133477e44d99ff6136477f44d59e02401426a8ffc8b0346d41f5437384124d9c1b940fb854a56da021c0fb191a0ed45dc400980120efc021457184720d6a2b4c1af02d604e492a45518892129211acd511a7e137c6a44043a682010c11a8d328a73038c04f4043a682010c66e853199ae1b0c59f452b817a3eb42654525a4163c32021d3410085005e00b92fc8a33005c2c64517802e1622285c0170b7d124600b84908147005c0514505802e14aa0f1c01703c50e9e00b83a684cf005c1334361802e0d820a3c017028d042e00b810a81a7005c0694145802e05120b8c01702e105f600b817c8a07005c39d4501802e1eaa108c0170421018e00b806281af005c06b44e5802e4a32267c01728ed001e00b80068997005caa643a5802e0e9225cc0172735129600b938e893b005c9cc448b802e321a23ec017186911ee00b8a468243005c0904477802e27ba237c01718d911ae00b8e8288cf005c67c4285802e0a1220fc01717550fee00b8c5287df005c52c43eb802e30421ccc0171161) (ReplayFast.packedGroup 6 0x43b4397460f94421af4391435986b2021c30787a706b20f341e7861b0e5e112406580e909451e96675895f0de22f2a307c3cd079e186c39386830e6a1d2c0a9879b23490d6604383590c1e0d643d280870f4e12bc34043598f4a021c34486830f56054c1b883a5009a0d623d5c6830d120e7c9d847a78cfe0a123d2c0870cba302436f93b4800b1b4434e872f000a07aa3d1c6610d011e8637994808f3f17242e88b548f230404841478f8d0a033c33086d68f1b1d143a6874b021a03fc6c9460f82a61b7a2c3c5870c1d1dfe1c3814b03b513362668b528efb2d4c35e8d268ef7357c3798bda8b7f1e1c462952f0de6257a2dcd4930b7216fc2d7912c8eef1d4c36386bb16322aa49968b6a8b731b1c35d85b917091dd62e085af1ae11d9e7878f7d03763e6a180c2c106024b1a25acfed09691d061c083a50d011cfe59195750e4d1cd63449215070102a605486bd0e6a1cfc2e78a268e6b170439a473d8e821cf42da873e8e8317042d78db50d7a2e0239fcd9f0d7a2dd239ecd910d7a2dc239dccaf0b6a32c201dc03b19fe16bc679472395f2080c1038a868e3b0d4c9a586888e271f4c865470fa7f60bb2383cb0b153a015c5a94705a2722cfa381c2c1060202ec62c47018d121a0c21783a48dff0e9427286808dfb3ba454b46e5823a4d1434446e38dc61af43638a688dc7288c35d8a308dc3023c50646df83b6198414243938d1210841c946d78cc613a20c6c18f041e0632369d3e706c21b6a257c661095d1b4629e852f01951b3636386bb172908ce05e80c704651b2627686da8d83425c0814347868e29fc6c746af876a0edc55c403d9f8e00f425146a78d4e36442de8a788d4f17242d78a808d4b152ca1546a3978e0ec464746a197920ec4648469fa266377a0dac70b0369067e304819e8d37425c604419f876e4c62043c3c7010e1a6c37d83e907821d4c2fe85fb0e1617c42fc819f0cb219e435e8d1319822bf46ef8dc91b4a0ebca9f4679966e2e6c5538b9d17162ddc32b86f10956065c6ff419f985e1d4c35a86c30d1e2e845bc8b39169a2dac0cf8b8c8b17212c2c540878d360f041f48753010e1a64385871704fe19d433b84e10d7a344c6608ddf04120ebc3c586790cb21bc48a2467987820fa435e8d1303961d4c40a83cf059e3054379941c89c3072c59b8b4b17362e743c58209075e1d6c89d8315102a1964378948084ff1d4c35a86c3129e2ce45188b4d17421e2c10483af0dde4512043c3c10d361bec1f481cb0ea61c2c38b87190cf219dc34f86bd1a2633046ef83af0f161a8432c86f10d62238447b8673117a21a41e7827f0c3611ec6e48073206612ac25182a3054a101c60a84e10662021c17646a187820fa435e8d13102a0c5435186f30d423052351ccc10ea654d483b8afc8d3f1a6c38586fb07820fa43a98b3716962e6c5ce878b075e195c34f86590de21ac44708673117a09fc36b84ab17151a7e34d8717166e1c2c5ce83e907822d2c0e58815062a1a7c3798b170d430f3c167469f8ea654d483b8aa68cf31a6c1f4870b07821bec35a86c316722d345d0878b075e1bbc34f8b6b0cf24d1c255827f17191a7e34d83c107d21ad4361870b17421bbc0e58815062a41dc294469d859e1cba2eecc2f0d6a1b0c3288b6b16722e845c685dd16f11a6e34d87268a531de43a986b50d86253c2948b392a6a2d3234dc3e90c6a072a34cc6990d6a1b0c4a785cf14611a6633a85cf0ced1a362e0868d29851a5635a86c3129e17045bc45979a261af45a5425b84b6165c1d983b9176d1a4e014801d04d51a463bc86b50d8614a41038b4c8d1f1ad436186f516d51a3635e8b768d1736ec6ea92771b4919ee33c86730d6219da33cc94f0d62194233bc3d9172519d651786bd151519ce5c186718d7a36ea334cc150d7a2c5a333c5550b5119666bf86bd16d119463bc86b525d50f6635e8dd4853f02a435e86b5223628ba0e5c3d9053e0f640e5464b831a064401f93d28c2f079430b80ca8c8302f403a463d9df61c2473793e7201118ee38487268c6b0f3c1e6861a8c3f15e43a8461b8a66150c06540f388ee032c16780f2806b00d430786c30c27242c6ce460f96e216d45ba40359b6616bc2e080348c1b0f3c06545e78036179a305c1390acd179e131835b008a4652181c01d0605177e19e83712282055a2eec75d04f5176e76c80088bb31c4499f86470e4d13a609a84e88ba71ab4355851b274516fe5ab85af16a9165e1db825a8b1b024413182ee8b170f5418a872e8a933c242a2872e8a631c4c22a86ac8a3b04040d943238f160c8a076c54b01d913a6093802a868f16f42d78a7682970d1c0a544d58f0e4fe225ac0ff011d106620c8d968137065c04d411f840e047a0f0c1e106a911362af850087db040409b437b95d20ee45ed431d867e02bc4fd81a306390da610e8129071a493c9cb851d03250c8e1d893ac85fb12fc373423b86122dca06cc2a501b108d630490a0843f081c036c08b00d900269a0800883931c2c10f416381122cfc9fc8b5a814b0c2c060400980120efc05240cd866642ca004c0090bfe033209fc6090a9e4282066c13f019a2f7c2f38aed1a56022c2ec8d57194a0ec46ae80a50012163c1e08a6d0be631241028d4f032e294c0e48d450ff2135445f93011ac5033609f85d91aae357405280090be6)))) (q (q (ReplayFast.packedGroup 6 0x44f47de95808b171e2c2c5879287fb14fc114864f0f36502a1bdc625078a12741cc434587d219dc346837b16360d142e483bf0b2e11f41fe85b910961e1c85e8570868b1e2c2dc83b3068916e60028529a9021cdc3af875b18be0beca158c8086f70fa433b868d00be001429b9415102a213ca86913d062a0dec19f86171f7a165c851958108fa17d42b490830f360f5406e884b0a520ff44c485b88a53165c3488207154d0dee02f8815062a0fa433b868d000a185c12d85970a520dec9ac85b88a53165c2e4878b0cee00143a994810a5254d43af8ac48c2f213c40a853706661544357838d0c2d1b1e3ad86c68c2f0f0c30b46af86ea508439f4617878a185a195c381297e11bc1308741004e119c39387290a660cac96986af03c90e063a6834106860e04340479f8f361cb22e4c5c9166e1ad459c45c98d861af466045318d6a1b0c5bc85c9146111f623e85308b2f165c35a86c316991b5ea0f92510dae014a372c33f04d2098484181ab0e811b3654f86f115551a5637286cc8d1b1a543bc868d0ced17160148027003a09ac2e24677929e19da214c429083a0fea3bec411088111b614b846c8eef1d3c5f3470786aa0d7409883fa8e0b016c1ad46e380b60fec1ab46c983fa07e42d04215842a1abe13081db00b6302a2efc1450352343c2f745bf832e527a2dcc5b917621bbc5d945b98de61bdc6414571a8322bfa298c3b50d5e1b0c54b447d87720edc3d686c3178d115638886aa87bb0d541ab813929090eee55186c315e90deea1f8aba868b1e7c1d886c315710cee38883c50786186c39683df03ca541c2984325868215c2055d4b701550bee0028b21189d097e22a8632844700145d886c3160d00f67a8803c8337001419d8c5c82c7001464186c31655017e02f85fd00be088c1f4825f033217dc30086030f761d4c3de877d0f8e3f7c0b186bd16162cc419282a507624e920b1c75f01122f6c1a28ca0810f0ce41ee405f87d2088c0cd825f00be1af458583b90eee1ef43af87c702c61eec17d85bf0bf21af43de825f161602243a98793107e1c1471c8b31010e02b42dc42fb80be1af4111877707d21df40cd816304be1eec3df80050ea60dec2ef82fa86f72c2c044931f04aa0c4418a872f0c9a0f9a02fc2230f8e1ddc1f4816304be1eec3df87bd16be097c5ed837b0ebe02243a988c50b7e211402f8d8b0e09017e3a9825f03361df45ed805f0b920bee2fc949280bf0f4c0448a6900be0e341f3931f062a0954188416384461ddc1f4825f0f761efc044875303361ef43be87c71fae1b2435e8b0b07720bec473903d0dc6058c5858089071a4c7c12a870706220a9418a8b310e5e0f9c39483bb0fa611f2364c3e904463f5c3de87770efa066c044825f000a1d4c5ed86c916be0bec42288e7207a29a42c787050ef7081c89847778bf600141f4825f044617fc364875b0d7a0224585819b0f8e3f7c1dc87a08d930224622877b06f6354c69a875f0b825202111c3e904be088c36486010bfa17dc1f487c129251b261f4825f0c06088a12fc0050ef2072c132825f003e1a0c344874d0cc2497402684e9249200ac36481230729088e11185f90f851d763c58787198d1b1e3ae875f18d5088e3e486c70445000604580008dcb1be43788c1a8d9b36143728c508d8f1aec36383e929262c645b587770f8a102c37c94270be22e32111c7c90d761b1c1f494930d9a2c645548b6b17421f1437c82228f9317ec3e1c6bb0d8e0fa43e187c596320ee455447c38f861d7c1f487c48f871aec36383e90f851f1e1f48b610d7a357a372cbeb19d21b9465547778912120c35d86c717421e1c3bb45bf8ea642dc2df88e68f8b1aec36386cd17422c643c393248f870014594470f8e1e0baa3e0c6bb0d8e1b345d08b6b10ce2e323dfc3e903951ef60028b1f0d7a31123ddc7bb179e1bc45ee47bb8de61be469447b988460d0427447b7a4aa41a40978394834f0a940458ef48293069c0a445df81120e345858b1f153a288c3af85de8003045c00047b38ac2076a3d8c04d026d088e3c382228f5b0ee41db8b088f4f0ce406c46ad8e4e536c356479f87660ec454b477f875e0ed45de46e5854a3c722efc3b9291d14ae1c683bd083e0d661128398810f1e7c511400586b200143b8808724a20cf4130826909d2030c3a8867f0afd0d66043800508561c020abc78b0f0e2f02081c4210d0102d6a2691bf00871c7c260402f820604da002c35907d20f340dc87170f5a021c3b883e902ae09846b48269067a1bfc013877f078206e41ac94930b721b8c37283cf0f3611ec2a480050cfe4814081802f0c061e9a002c08707d20f040dc83cf08f61e6c2a483c70ee209846b48269067a1bfc013877f0dc61b9413283590e2e27ac1e681b50ea60014984852b01121df438280430bbe066c1af80b50de2350a2efc1250bbe38f20abc1b90e2e0f341f4835902ae1eb61e786350e5e1eaeac083748e472a6c5978197168d055e04383e901661a2419e83c103720d643b894930b721b8c9a283cf0f3611ec2a487232492421c5f694bf02ae1e9e1188e3c8e47021c1f480b30d124d1437186830cc635a43b8835903721c5c19e89eb07820f3430186d104623b64382819b0c1e0d7c7938b5683731c9c0dc8728800b0f340da86810cc20f3c36880050e2e1c9a295c52b2146) (ReplayFast.packedGroup 6 0x682322c207042518be7468e930daa39f2316cfad214656047aa43bb93ca0eea313c40702e10d261a482b10c2f0eb4775816a872710841fd41038206076c1c9442784921dda1a5c265084e0d2a30ad2130b51184e9b887b906a9066e0cd833f20d23de483f826907d9183e21183fa8bbb07648ca45cb84ea3e1a2dcd09727c1164e36081368b2305a439544518e921ddc22883fa89a318c4268458b8d061d342374581a97e180c924446fa97e11ba11bc15b2502525c05c81ed046d15ee2c08abe869710ac0b886870e9a003a0a4c34b029112be32e84ae86e70ebc1b94471875e11c20e5c1cb0c290e7e1cf8a7287ef0fdc2bd41038cc2040a1bcc7530b2504261bc8108882f1d4c20b4143875e050a13bc75504ed0c7e35394f081ab035418f446788ce1c1a2c0cac30412281a2b8c04d23991596a4b8c6102b114a6311910103f22ea2293d11f09c3013421c44c9801e2d3a0fbc711267e0f0c0fb872c88fb092428044578b9653ea1fec3cb0792032a1ddc59119dd0c4631784a485270a4c56883b7191d0a4e1d783b315ad06863b6851883370984192419385ce49e20c8c5550ee6115c3bb82e906ad00d60c880352acd053e31183e10c9d017e02f814f18b5017e2e085b518ad00d60c980ff0321001e003860100420fa4003805f000a1de442785ff0bf217cc0cd86db0e5e44f401a859706620c4426481a10cf60ebc2e480a90f6d066e02f884f0a86129400283e900be001c010884f0a86066c06283fd0d8e148c2ff85f30bf200d42cb84c90cee0684149867b0b6a0edc846860907750ff629985430623155418840a9867e02a21a2c74f0e924d5c27f4007868a180c0034345800e008402f83e908fa1b6c01a859707fa17241a283af099217f434685b887fb213c1fe447d80be150c29984a500be14fc1f48021006a1a342cb847d0b920d141d785b909931a3c32c86f1173a1af46ef447d80be008429985430796066a1fec3cb0d3909fe1d7852884a71d7c3ad8c80829f16bc63340078042017c00380b9017a150c34e409184c602441784035800a1de400f83470729001e02f884f0042017c00287790336001c25280350a7e189c10c814e806b017c1298020800f001c01083e90336017c25280350a7e189c10c86af07960fa42cb85c9075e017c8c98315000a1b1c4c7403587d2165c00286c7006a19dc1e590b711da229402f85c9068a0ebca40827f062a2054397868f0a46196432286f1040e15c213fc3af131d053e1ca801e81530b3c1708eea800f008402f800507d2001c2a8819b0796053c05482530cee165c2e4827f0c1e0ebc33a898909c2099e35e8c8084a7099c14f8027098606a4302419b859e11ec394414f8aa200841f4805f07fa165c2e483af000e19dc002950d0ede0314318814f06222ea482f85270abe15842f38605005614dc40a825d062a531c1ad825307aa07ac08982a3108a101c892887926fa066a1fec0070ede099c14f8561029a0214302434784ce09941c0812306b50cae131812b24a9078619f81e11ef10c463b780cb23e618c42d142fb8a66088e38b872c80430274300802082c711242a880b904420e62010c05f013a17e436b809d07d2017c33b80210d3216d4149876f0aaa04b4097948b083a1602010c3fd07d202742ff80050ef200842f987b7067e04e484183cb035d00862cb847d163600143a983450042172446f875f0eb617cc45f82fb02c6088c63a930119010a4e328867283431e243c38dcb0d6a373a04ec05f013a14fc003884f07d20ff41a3409d813a0a4c4b6800507fa162a04ec29307fa069c02f80050ef202741ca8381263e0d5ca5f8261024a1d0204ec05f034e0a4c301884f02520e041ad94bf04c202743a081a1019611ec14bc3050e510a4e195805f034e213c14f83fd07d20014a8680a9000a1de41ca82310ea63f147068f951442183c35e8293052e1e9456c8bc9062233a2195c05f034e213c14f832b0992495437286048353159431681a90bdd0cae1fe80050656162e05d80b907a10cae1fe83e904b6017c0d3884f053e001419586c70e7a42dc477884b0b161af417c94810f4a35ec85e86cc8b171d7434a94808a933c6c76b8e251ebd132609581230e6a1096130874086574a6c3978729238e1e6c264421586ee0e04a5f846f013a0984195874108f6009c10a43fd80be0da6427837709490be63c5878716750a7e29b8273084a0be440a910f0cc207aa0d3c1a70bfa0fa41b481a703320d143018b1b07fa0a7c00285c90a520ec433443fd87d2069c0cc86b50d8600143a985c916522c6432d8ba086d30fa4346836907f9008685b88e7290200843bf86a280431ad435083af00422efa1fec3e907f90da61b481a687fb069c0cc83450b92165c1d78603163616e2003c53f0c46112487f8549000e193a1a2c78b0f0e330c3ae43019b66184a0d3c3e900be00143bc83450a7e17ec58d81a70b2e11f418083950d22172419f83dc8603069c02f8345109e14fc1f48301015a0d1e30b83748603017c1f483450bf62c6c0d3859708fa14fc3a9858b0b91069e1f4805f068a14fc1fe8301077e17241a3884f0bf61cbca0585f106661bec2628551013e177432c86790d7a2bf460a8ddf0d3e069a180c3010a63090c19243478a620d1c31185490aa11abe29883468d231d4c2c546178e5e)) (q (ReplayFast.packedGroup 6 0x1a1a085c1bf05221522067c0cf026a042a0f4c0c30afd039601a858f0d3e03920c7c5eb0395039601a85f9006a03941ae857d01ca0d5401a85ff0e9a163c15580b70d0e0024984818f0e4e0fa495e418f8fa6143c0f48398820728fc6068bb51786304c60184ad1579039601a85ff0206039402782170aa5039601a858f0f0602dc08180e526621a4c0c785470e4d063e8dd853481cb035c107813504c21e8c0c740b781ca02da10bc2610846063a107d3910395063e1fd84e882071b4c9cb40e599ea16ea06bd31b0afd019e79f8f4705a23b3201ac03500ce40d404e811d266e01f41928dc506b6495405d874d057e50f204ec38d0da9019e01a9447013a019c15580351ef651ec19780d70c76072a06bc32522560bcc0814067813a00d403380d7071e0f9417987290e5e1c3438494e71c4e13b48f1853481af019c04e80d701ca1cba033c035031e019c1f387290e5e0d343848797041e478c0e5420f809e1b5a0c7c3df01ad040e117800881af00d4385832f013a00d406b83bf2571035ea2686e90e9a0f7204ec035071a02740ef906905563dec3a4863d039502760c78123025600d40818225042e1b4c06b809c8207063c091812b071a00d49cb83e7013a1c34392870908c6083c08186a323c61a9a107c52b2571040e37691bf0cda09aa04ec0791d12036c081901081333a2403cc0db0dd1019e1c783e6806b01e401a806726c23714192869f266e01f41c7835b24aa02e419980e705e6486c162808f1dd2008455e406780f2026403383e120d1019e04c803500f2019c04e872f041e1a2204ec0670e5e002404c83e1006a01e4a3d8325055602646d7929305e615c41b0809c80cf00d403c947b064a02646d7929307ca4c7c0334099806a01e415582f3064a51ec9498099067e41a492a817320fe0f7c0808e5f026e0eac0228ee900422c720b9c6db2036371204cc07928f600d419292931b5e0264033872f006a01e415582f30aca51ec19292931b5e02640338115058a14b401a807905560bcca3d8325252636bc04c80092612027438894e680cf01e415580350666019a04cc03500f20aaca3d93b50d121a0c539874d0cc20d6c9a585fb09da3b640b94067864a0b14179800900ce08bc76c809907e629cca2c86ac81333b64832848d040213d4393937f01311236809848d1d3108be39286cd013b4c24287846309fe08ba033c6c5013a33146f18c19151e0a940338e808acb0c946d7947b25260aac2b28e6500ca027451a42958c424e3473482951f5d18867e086211f4d00be026802e8c9b30bc51a8a31143e28a45198a2d143a28ac3a984fb8cae0ce427d452d888e13b4774897d06b638f4296808f1409176e026843680f300d408e80788a8f51642ed4535a6120022117d1bb0a1e118c99885c4841f07a432684ed0fa503960f780ef01ca08ba03cc20f00f20f8c39743bda8b24af41f99330841f01e401a81ef03d319348a540798a8e01e439740e58a6a129203cc03500f207a41c782f30a8e43f408a8e3d01ca0d341f494e709764c24027872909761e5c36b930881cb1b6c132825d04c64f9c189851301ca369c17684f127e103961e983bd083e1b44072820e8a8f0f7c0f44173804205ca25dc02114d9083ea9684310d8107a603c80350aca4e5c7f083e706ae443c29687490f020bcc0478021143101e601a835300960d442b29397026e0f7401380790f0a01942fd82f312fa4cc4230930903d101e601a83530096538c2b28137004e0404082878500ca0fa423080791db207a65118a690d7a29b203cc33303d2151c2f786050a5e129201ac38d006a01e41c6820e806b00d40c7c38d0902085c0c74481871a12020fbc4bb0bdd00d61c68035044a1e14114812307c607dc0e5810318b107de1f181f6806b0e3401a46d789da4812317c7250a8e3ee414c862e8a8f139c2a346d5841e01e2366c4ed0861063e3b5818e8b3b012c1228751074e1984135447588ea0a5431744759fba16747f744699cee3f5423a8fda80a30144234418f98ee063a364c027003a04da360c08f1b6e2834508840b141d1abe05d80c5045d00d61e080348d4f01dc00445658aca0cf433c407986ba00fc837807901d20f9a351c4cf07ea098421b420f841e4bc2234ce751ce211a4739448186ae04240c4405180a2120423a8fc880a301447e946a1809a013c1ae40ab8e961d1c05545bb8b7617342d98a828b772a242dd8db88d3f4cdc08e835c8d3b4cdc08e934506b61d3c2bf44058e9a1012274c4e906ad1a6609e8b868d2b04f464246919b2a04f463142cd96de12ac5c84173859a35145768d391aae29b462482052646045c0b9467b854a2fea30ecb01198a321430e8dcc837b49dc2a587570eca0ce40de451b8a3617d4319467986aa0d5c0259058893b114c24e4677a6e209942b8c57106b90e4e069826526e20d5409583928c4f05e4042c55d0ede0212069c26506b6034c3a6914c8aeb044c09581230c4e15d2069c26506b6034c3a693548a53188c33b82190a7e14a233bc76f0c4602b48cf45298ede18944e88623015a468429495930d91079e6cc85a081f318c416740398a9a4c14365949d0956175c01c80f903ce455a079c61b01e519d61d294d08ce719fc9f04669825e051a32cd255022604ac0918575074a4eba328c26524aa048c08141a18cba) (q (ReplayFast.packedGroup 6 0x19405583e70456154205bc3c1016e02ac0328175041e01241f3822d24e2154429e80e109e908ee30c824b15a508b603280b7045a4cfa117c4751f7105d605b804900ca02ac1f38175045b1e6c066831084431e6c2888666816f01240328769016d05d60ba83570e9e1d242cf417582ea168205bc0ab00920f9c05b82250aa201920f7c79f0b5102de1e0804907ce07bc032876f040202dc3508221084e0d5a110c76f12fa155409382e908fa171a05bc06500920f9c0f786af04021dbc83990ed045a08844b19507016d08862aa879f0b4502de6c080b6840305d48bb40b78ede021424992bf099901260248603016d07ce1d2875081cb09942c54049809202ae1008064809303940558065045e01941c680b7015618041c280e503e60d6c84392550e921ddc124804907c214220f9c601210e04c41a786752695039605b80ab00ca03941df8551069a0d4c1328221021612bc397926f03e502ae1c780aa846f231c01384c6816f0f7c05b422f869a19fc08541a7834e2bb2100c3330aa102260448008839f03fc00441a79a5634e4536800117bd05ee1668ba482e7091c9f040b7816e01940e7872e82174f84a6887b281130224247848309123a5a07fd30922d63cba05bc065016e053c05b80650a8a154206ac29b1c6102de1f0838f01fe02dc03280d503961cbc39485130c0a1e6c8779531077e488404240d581aa0d34032817304d2098432e810a82e70e3c1c680ff016e03541a981730e224f9a0b9c13912c6448471e84bb034e28d43628a8e81ff01942aa80d5069a03fc33980d500ca0d4c8af41679c62388c9ba81c315da1afc58140ff81aa0d4c1a6806501fe098c8af843507f2534207fc55322bd02de06a834d071a0e3c03280ff12c6059c83990ed016e09a48f1876f240902de21880b682cf0e3c1c680ff12c603541a9834d070a01940b3826904ca197c8f1926d240a028437690870eb205cc89092c51c7a1b820b9c43307e6421c4b18ed90a461f4c0aa92c50b4238f404786071426423450c416783961994117410b9dee113401540ff81aa0d34032855501fe197c9f040ff81aa01941a680ff071e072a07fc6652885035607f85fb01aa042c1ad813b8e9a1a0a085c06501fe03541c6913f095e1a142fc897c81ab03fc2fd838d01fe019406a835b068644843118ba881ab0f4c0858431070a0e34192929307c244fc72f820101aa03fc032817b069e05cc2e2838f0e5e1ca42f881690a8a191c1899045083e417c15f8c710012123c0d38e21163903560b380d5008a0b24050410b8bf203fe1c68065021604ec2ff83250d12108421683fb00560d6c07f84af0d05083e276872e82770e3409d835b068601948908ba90f361ca209dd13f071e0e3409d8963070a0c949498295069e042c032872902e61cbc3cd85130b8a14f480d84e70b42417c20f8c711a1241c438a8ee9034e2c720e7c53d0aa104ee2ff810b80ca0e141c7838d041e0d6c1a1810b12c61d243a783e1224253f45d48e3d052a181c51a8a1d144a28b4511875f2945042e1c28065041e0d6c1c687490eee0d041a1874d0e9e49541c785f30afe06cc2d3806304920fcc949800900920bc418682c507c244845d48d65039e0a5409d84570216388451f85cd1825042e907810b1431073e11b81cf08ae28d211bc08f0df9083e1f0913f071a0e3c1c2806507a6083c4b1832512fa4a4c14a823b008a0284164823701ab3d4c74c8fcf1fe203547cb423b871e0e344b1829512fa44fc03283d302ce08de10084af0d09059e7a98e991f9e3fc47cb89c901ab3ec417b816701a9083e09a842b00ca155489f834f071e14040e584af27c1073e2e885cd173101960328035039e04a499b41cf839e019401a835d20aa0f9c10e92b2839f019401a838d023a4cdc03d807d206a495400c82210a11063e32e878c816f0024044c48d08fe121c7514065831e4e44107818f006a18042fb8603293610c40328265065e112c73f83bf07864fac1634065806a18040c78603210e526c0e785fd0bee0f040ac83e9016e1a84235823721b2075c381896d00ca1cbc39383330e2e1292032c23b06660f8c03280890c9a18bc54a86bb152108ee394836107cd08de0c780350c02180c218931f016f00d40e78601031e180c84383c102b2526c17985fd0bee08dc1a984cf03ae25b405b8e3d01123b6460787d30b3502de2fe860307ca02da11bc0350c02063c30184310d061d342c041cf843a04a4240418f806a17f4301860105224cc4072826504d24e448f1868113fe4a3c0cc874d0cc20e5c1e094cb08ce1c740ed9309046e056e0888089039e38f2044c089146e292c52e8a6d14ca29841d8838a81cb4854343874d0cc21c1205bc22118b102ae1f481ca806b00d42c7869d01ca063c1a9803501560e3c2c785f90bfe02dc155842304ca076c11d8fc702b63b64397872707ca1c2c25d8e3d004212d4576415b806a02ac2bb80e5031e0d342c7838506a617cc2fc85ff0556108c0ed87d302b604441df81b0855746dc2a993e70db60cbc223918d05d9063e01a80e501560e3c1c2857d00c60d6c004818f1db2083e1f9823a831f536c0c740ab81ca0aac1a98385006a4d7c2bf874b0d0208ec055820e855700d43c7829187d2083a11dd1bb28b21c9a117c70929e608ec77d4217946a1a6459641bf8cc6) (ReplayFast.packedGroup 6 0x2c0c64484ad1ba10e766dc8cbf1b8e377457d839d1af916ee5c88b87165a2ab42568b3c8b73039c6dc8dc70a9e31fc6ed8cbf1bb21d8c2d8c339263916be385826121225132202c405287a421495b45a58eda43fc31186148b1712ac7c9436d81ce0db468b42d59996192454a8b0505aa374a216c42d15b60ecc6494141828229ba23fcced08fe29ba0a1c207028505d604088f702ea221c6318a7b1b2a368ca5c8d9a8b031a4453d45778672454a13bc7af04ed15ce0738174896b33ec25a8a7a881f1b2411c840e8ae30de429581a504b614bc004456d834a0de42268cb318c633ec17985008a27039c1bc8d17198a37846d48c850a26378ca1a876306724db2297c0e70eaa1e4c41f852e81d337346df80e90c1237622b2cb031b823744a118dda8aa72bc4579927715f5151e6d892771b8d14ee6ca8d9b2846368a29accb3196e49dc65f4457a86a15ca1c7ca8f08ae0e3a1f0c3e117990a6e871830b0845044608a81f5022108b65b2837482db10c40b6928f1ffd015e27e837902da096c947829b00ad05b6116816c8497517c12d844d11c2092c41182f708020e5a249c22d04b611f428a8493286a15cc43b88230a5f1adc14e40d981b23322296ccc9160637046e88c891b0e1e9c60e44238e16108a13ccdc11b56361c13c8dda853b33245818dd1053a322202bc44d1b062c0460c838500ad10f658d825b1b06378c6628b011b9a0e140cb84ab087914ae68b8de3198a3214a9d8c18870b0e146f145138a26321228acd831bc633145808c851b9a30643d38dbe81b32c0c6e08dd11b0e036460e45139bc6331471c8c188a2337046d585ab1bb50b366c18cc5160232146ec8dcd1832022c166450f8dda1b9c39092b6843f08c410f4501885a3c64470404380f2010c37644ff9b7e2a3c1c785b11b510db65478dcd198a36a422b854d06d90ee61dc947909ef08e41d844e981ce345c52d8c371a3233b467d8c931a16344420886530ec60ce42a685c308811336004845f01fd12ee2b085b88003000452d44b78eae4fe2246c48d149112d66318d9519660dcc6d1448d949a0ce4246449381ce318c6cd8d951b5636a4659849312ca0ce441f82768927318c6d68bfb1c7232ca247c67d21e6194c6f2448d949229bc5498a8314f61d8c244c6530a961df21f1c231179a2b6c61b83e319d9121e1018af315f62bdc2db93dc843f087c52d43e39a060e640458ec887c32ed41f08c1280db05041188481040601b20ebc1d703920f8c241c745287912065648af315a60dcc57d447f9afa32b462a83731ae911f61158bcd15b630dc6768d031926342c3d38d1a80032f3456d8ced000233ea10fca3f14de286410f8a8888eb1a546df446b83b20bc21b6c3af06d9115e6d485c31bb111363c587871995111e6e68b01198a13dc642443592c638f2217c077034d0f4e1e98d16885b0edc1d78ad2884f37646e68dbf151e294c6424421979a2f0c51f8bb5157a0b5460643d387a637621fcc01d0e8a10841fc8863020e1ba21fcc01d00361c8438f82bf09821bb20fac1f50361041e848830b07a200a42b6405f80be00ecadb83f8808b205c02281068847474c3ce430d871651e2068d11f01a1031e3a78749061a0fd42f884c126b6031c8cf44218f2a521c373441f88ca073e24f81ce881f19bc9ce42fd81b60bf4015440d8bc21e72148c70b0522072439587451fee50f2202c70b0a7614bc848943d0e8a542c3ce42918392411414843fba90e13040638e2a80d7089c03543f98e7616bc2e08cb483f318a43b7808503f2467a1f1c70b288e1c9c7fb8029208909fe3c5827e83931c2c0e4879c8413186c24c42038412080c57d43e1978628fc1b98c0287a72a3c6428cc506e636fa100c2010732082457d42d3a7e651ba115c22b05a62f321dcc61704a20ec683f80c502d50b4e11582d28733296c1008ada818b03141608eea864b0ebc4628793108a20fc9fb424b864a092a1cbcdad17f632cc6318e3919f50e3e5478da91b9a331458093a11a2d0c9668d83b716090c461928310871710bc3074385998a0a9460c42f785ee32b21b0d20b20ce27aa18fc31f0a2a1d8c93a432587620ed4649431197860ebc5e642f799da31545f78e391b110bce6d6867b19650bbe3a7840485d70ebca1542e983b20bba169c3b7157908660fe821885570aac37a86f717c10b360cb924a849354ac175422d845a09246d442ab97ee1be46b5429b91ba4f6c12542918e8a083a125cdad1b121a946e142498816103c6c1422d881a103c6b7422b87720ed456d4201840a080c68841ed83da08020a0caef195a31546bc82d519d9027619f83fb02820272107cc710dcd07de54a8a1915062a145268a8f14de0e7451f41ef95e232cc5fd8d6f1b361a4404581971d8d05d6a1a836c82c718ac0fb41558ede1c7c16940e98c3a36a2073c7890f1632ea04ec74d013a0fea066c4111b11027625b86ec80cb2a4c6d585c31bb501260328049019a027434f807d01d6053a066c04900ca058c1c2838f071a04749a2807d206a4cdc03d80bb0172039c07480eb24aa0d6c00d8019003a05543a787490e9a142490d82f1057e1a1c05e8009019a117c0f740cd8e220334a44857f12c63ba40478ab5137e2ada0b1c6d5009102de90585a481571c1c12e82630dc50126055804902c60192055c0b70092))))) (q (q (q (ReplayFast.packedGroup 6 0xb3402f8055097e13848cd41f19bb22c041038d1680bf0de4295825705a100ee003870b00aa07c406d86e905fa178415182b91c563ef414a803b09c60c6402f41ef8826005c1a99499022608b40ef85fb0be253fc28e85f90d9208e41488b1b185e103c3ac800703ee01a424981ef08ae21f445984411786300c5a18c1f17de09ec6064457a606115c2088d7488830964220848e894f2bdc0458d78892708ec28a444784ea12ac0458eec887710ec98044418d723a9a116c113072a060c0c2812f0be217ec0eb80070926002429f822d0c9d104e1b48412886708ec2964067827a09d40334413802e0d4c202c395024604ac1fcc3a50d050e8e36483770a7e1cfa034c23b00d1005e00b835684af001c22681a501f6095c1384323800e111c2b842db853e4a3c7d9832305b5026e04d8c788647001c30c8fc5186e09d468c431b8b5631fa16dc26105b6001c2268ba516a22e8c5c38b2d163a2cf45be86570ec20ce471c8757286a46c216dc65f080901a63088b1c802f01a42fa801685a31ae468c4257863216eca9a824b8d72332200bc0170af601a42f8838d0be60de40778257000e0694226856d0a5609c412c824b06f2001c29585bb0b560a3e35c8dc084e3096c55e8bcd27f2304a12bc57b071a01a400b805506b61c2c04c801b0bc21e74848851e83e30a24184824d287903be077819d8b0e2e645c385ab16f903be12d80ef173e2e1c59e8b6f16fa152c3c5942a81df096c36380ef216e239c477884b033a42f42cb419d954e2a5c1918a9881df253c5c940558e161bac37387450535005e03485f50af601a4280838d07f216bc31e80690af617c428083f90be616bc1c6825b00aa005ca088029004e00740508741251e17940ce808e80ab1134a2f8cfb179a30dc68c8d03192633b46888d1b0eae0a9419c876304ea195c2a585ab0116021c3a184410952129c40f87af107e104c16e82db04e20d9c1d182570636015200bc57b00d217c428085f3071a03bc947803d2a1a0d6c13082690e82177c00b81f100e611ec94d872883e3062c91085490532387a00bc57b030e005a077c57b00d217c428083f90b5e1134a2f838d04b60a3ca0780ef22f2023c0ca862b040e38149fc40ef8af60e3403485f10a020fe42d7828f281e190c00bc2690af601a42f8850107f217cc1c6823309b24b4c0f881951f3e519c00b84dd004e544c0779071086601dc6b08c4908e232920f8c1450bde07c4397428fa8be485414482c50a723a2c0c3808f032a18ac1038f8d1f123e0c7738e05051e0b44a9a8bc28a730a547de8fb50a72190e5b6808e8c7b2b6c07dcabd063203ea315cc7f1bb611c465f4501871a18ac2ff803305f3001c17c8ba516a22c7437985008c5717c41c6825b07f22e645a88aad163a2cf45b7878b0df24fe43ab85f316f90fe62d78006833f1ae413c40698af60e3403483f9059a13ec223819e8b67194c11a44478a6e18ac40a419f800e096c004819f16a21afc68c419f834a30bc310819f063203ec2d985bb2a6a081c3aa84468b77376c35c8dd88b671afc664419f97222e645cf8aad170e16cc3aa8207033d13ee38594470e4e03c494d42cd84b6041c0038c2f034a11f416686210eaa040c30883190f2603ec425877a820f1c2c0e48745287a041c37343f98bf615ec1c6806907f2001c0d2825b08fa188430885f906f2144c0b786150d7214b21fcc70b282e07243a283f9287a3a241ad40698af60e3412d85bb0b5e001c61780690bfe0a7c94786191a1633ec61b8d191a06324c6888cdd1a361d5c27d46198c4207a418c861901f50a7e427829e81f72b4c56480fb1609186618c8c2f0ba21d5c30a86f3090a54d46e38c7f0b9a376a242ccbb196e32fc30484848c2b185466541e997222e645c38609092d01a62dd857b0b5e18141c6805300d20d6c130826903d118465c88ba5155a2e1c5968b3d0f4e2dba034c00708fa188420386110c7a186457b8afb15de2bcc57680691609186600386188c7b32ec6568cb7199632fc0348ca48c330c6430a82a52b6e31fc6248c5518de01a463c46158c7a322a2d7c5af1ef516ee2fd85ba8c1f18f4665449797222df45568b2d092e2cf22ddc57b0c320e3430a847d0bf2183c31040d98b763ecc06c45bba42a397414480d882df039c57b8aef15e62b4c5818ac9160a259425587610b75036631083190ba218ec2df83390c7a38e40b780d88b7f312462a8c6f18f2322c2d6c40b0b5a16fa31ecdd30b9a379231dccc9184a32ec6568ccb04ea12ac0458fbf0a723bb2317c53f0e5e18ae89e884f1f7a1eaa310c5eb1639183e23e945f01ce140431083190c1d188623e80e728be140418c825b0ba218763ab90408a032e945be8b2d167a0a943ab85008c330e3400385fb0c2b1c2c4f881072899183e5788ad30eae54222f5cbb5183a2f0c55e85cd18190eee0738d0b19f62b6c6818c931a220eec3ab86428ba3366c6318dab16fa32cc2e6c19708e1171e08380b48af7171c1ab4099827202620e1c2311e063f147948f951442070c2bd827515f1171e1ca836986d201221edc3db150917166f286b9174916ee32b8086891b123454744ad84761ce406c87610ec631ba1edcd9b172231e46e88db115ee09d409e83da873b065c7b54103873a304a010c0210476040c0fb8515073a16ec35c92eb1992) (ReplayFast.packedGroup 6 0xee363803b00be01a419c85c880bf30cc02f8c7a80d30a4c1ec80690b6a19c2034d0b711ca20ac1b182751a264d6457e405f958a31cc08f8c6880772e2c5538b37170613e45c94021869619a41328035072a03bc1aa4017802e0cdc04e805f00920364010803b0bfe17d41bc80cf00d203a40368099813231bc3b08c8881331d8c3b28dc080db341c617806d0caa232c44686b90aca3322034cba3165a1d8c033403b86821d3410794c109ce13ac24c402181b2017c04e80170e92033c01080c7007601a41c680fa80d311341a082c509fa1d3c3a4945d06860564040848d00aa08f409e8441116a21fc0cf405597322dbc58e8b8716fa2ab45cf8205065900ee2f9802181b2033c04e84fd0476017c00b874f0e9251741a18341066e039c06382c5092601a43aa80d70042042409e844102de096445688b5116e21fc40f827900aa194ca1a80990f5212b401d4099a86a22d443f8099022604ec066856e82770e341e2835d0d2611142638189044a47ec23d822e8043020401040d7819e0364063809d0926040c034801706820b1427e805f00921d3c3a4945d0686163c214815903ee04ec01091290b6e035c528835129fe0c8a09dc04908521d3c1a7857e81f70f1408d8359094903662fd805f002e1d241bd80170be2033c0638069013a124c07384fd00be1d3c2fc83790e9251741a18337069e0e340ac81f707b6259409e844101b20c7c45640d9892613f411d8379088205bc12c88b5116e21fc40f90a500a9033e063800680bf027406780c7000e03642ff805e81b317ec067c09d019e031c00380d90be6017e02f82f881b3033c04e82cc819f02742f880c7000e124c03482170459031e0ff8016813b005c04e83810091027600b825b018e04ec1a682690bf602742ff85f505b5031e00b874f0e9251741a180c7019e503c06c80fb2ace0d441a68381251e06340e140fb86861d343a485f3283e50040ed838b05de0ef493f879c81b3033c00b834306821d3428784cf0d01033e09d8016818f17c406385f901b1031e0638269002e0d0c1a0874d0a1e17e40f740c7802e031c2f880cf01b1031e3a680c7014d033e1a1838b019d03be1c580a6813322b445a90a910fe154c29a853b260a151a036cdc3191637746d68b051bca332c6e9854b0b65019e5cc8ba3165a2cf45c38b7d155a2e945c886570a9608d200bc369002d01565fd82f3281235ba01dcdc31bba16ac6d640338f2e513200bc067002e044c02a806d01f60de40778141007600cc12b82f8807701b407d8017022600ec033805501de05041bc84fd037a026412bc2570a55050668b82d116a1026627e870b028204ac04c835484e3368c5788cb317f608a618c9534837b06745b78b3d173e4ea45be40ef800e00cc2cb86c701de06f4346827f0b9106f615581bd06021bd43ba41bda16e239c43c9539037a1b0c60041bd8dee1be46b940fb80da01540338017022616bc0a185f501f5050e003844d1a2230dc68c8d03192633ec0de8d1a81f7001ca2f82f904b603ec1148319028508a6003844d17f61d5c1384143889a18746d18cb318c60bcc0a1414187c208c4a4b825b022653fc23f821f07c61204101808b1dc501b62f9805580ce01b40a0805505990506036825b00ce005c089822909f6001c14f82f9251e08b40ba86f3028108b60038c8b1a36183c582422980ce1814036c067002e04bc2ff825b022653fc083800708fa1084a2f806d043d07be3a0926c828315cc0ef83ba80cf17c4033803b02820d5434981390092005c29f85f907ba418411483a70f32193a0a0c5f100ce005c0f7812b025e0de40a08e8904d6091c2fd943d000e2c6c289806908fa18840b78615042f1ae421941ef80ce00ec2fc83dc828300ec1aa40678076005c0338355009609840a0804902461d020a0c01700ce01242fc83a280cf17ec00b8067025e05042f880d9800e517c12d847d00d218840ef875702de18bca0080d883bf174457841758bd62f320a0c067002e00ec1aa82610cbe143c09184cf23c5019e2fd803b002e044ca7f80670be2001c0a0847d00d21084a0082d50632077c7db90d102ea0a9431d8ad282eb3bcc0ba8fe283bf3fac77c81758956129a033c5f10cbe00ec00b83550a1e17e436485c68077005c1a9841303de00ec02481df2a1a05d42fa822d051e019c2f9808080cf53fc1a981df293217cc11c82c5042e08f4033813d8d723072033c25900ce3eac152813c8647096409e865500ce0a9436e8f9d1192207c2364067999230945268067196d04f65828dc319162a546c4808b027a3b2a11ecde11b7e3214547838504ea04f47a34217842e2e945b78b99163a2cf45568a35047a022c152820507ca3b82147c03b02ea17d40248007045b17cc36484e1051e14cc2a18465235e127a0bac03b0092044c11685ff0a6e0de41478c2f000e08ec0d281748523109c6e68cc5032e2c02147c70b07be1caa116c22d0d9208e40408291004108b601d804906a610ac09a8323045a07dc24980690042040c2db828e864704d401d835308560124116800685730ae42e785b514750ae651e85bd17fd09ee13d85cf0b6a28a213dcb810b7a28b2116c70b01b61b9c374857d07860afc01484c103ba47a49c3403b86a60e540c2812b025e048c01d85f500ab13ec191403b859a03bc01d81cb01de)) (q (ReplayFast.packedGroup 6 0x9749f084bb00560ffc110413b811612ac13a82591dda503c7d1411f80be072200fc5ff003d0466118813f1ec63e2c70081970736374c96f8c0c8043324c6648b3d184a2b4c10385ca803f00542fc8231072a15543b7945d03ea00840038c2f046e10b40368119003e01743aa82d30276047c57b8aad16062b2401bd4eb105e00da0a1c24f1b4d04ee6498cad15a632ec66582070b150466003806d085a30bc1ca81f528be046408f863d1559047e118813f1ec638040cb93f91a1504660038c9317862cf456983190c7500863b781c908461c2c010410f96fa2e6451a85c3021d03a60748c7e821f2e6451a8b91040a42c207ec4e12a8e0d6a074cc7909de292206bcdd1152636ac58184ef1bb5033e02490ff0c460c4c1e281c5029e193c24581ed093903362268ba3165a2cf45d28b7d172205ec58e87630cae1d5c04dc54d010d019e02485550b1e490c09a812708a207ca01ac6bd1afd008605d832906161c3c17684f10e55005e00b8a34802b0054010833b0091008600a933f0e2207f414b83d0802f2e645968b3d170e0dcc5a84015802e0054010809b00920cbc06793e70e2e035c01a844d01d20204033809d023e205404c80ed0672171432a86b91b8236ac753839080cf02642268379173e019c5968b3d0bea0ce406640e9802e026c19791930091035e1c68504819f0cbc024826506ee301c063c5830d1102c632a86571735026e0108015002e001c06380cf0162318c6378c2518fe2b2461b813b01ae17d404d40d7800e318c637854b0276113421680fd18aa50ac64240b1802e005401080c7019e001c226842d016217d4084806d045a043c07486ef02320ce406b41198eae10b45698cb7192616ac242410f802e005401080c7000e033c05885f5021210b41328061053e034c1c9928f022604ac09181850aea050c0b88877110229cc27684f31046212c60393f7053a3edc652827508d102c6003842d01fa02c404ec09d199103f61328061242a46541a382891d164a3c14a83312a5248cc93585e6819f001c2168ba517462cb459e8b8716fa0ce42a5875703d217d499086f116dd031e0038099089a17ec2f881091a0e1d5c034822d018e017407686550eae0264216824b067203f446588390539031e00380991a0e04243ab8069045a099403092151cba0d1c14480c7184a16fc56440c7818e033c07e8b031b8237442d68d6081fb1d5c32b827d01f720b4a7540cf999232dc65d8ca504ea12ac20584431f9629cc7e840c7995a2bbc6c38ced0b9a35e2034c007089a2e945d18b2d167a2ab45a88b910cae0ce40cb8743107e141a030c3950ced008600a8017004200d42ff85f90be601842c793e705221bec16980690496171435c8655160637046c382a71ba101a65cc80cf1679018600b85f30bf200d4010806100bb031c662403b85123ecca7c4035802a001a010c147069619a41328035072a184a00ac017004201a42f8870b00ba00ec9f38015085a03ec0588b2d01df3214076c6b9191102c63c5809906f20ce405880cd01da1ae428840ed8f16026419c80cd01de1ae40768dc081df35bc6d18af1038233ea066cba3170e2df40ce848916dd02c65cf8de103e202c468b4015802e1c2c034802100ba00ec2f886cf01de00540668267164d005634686c7002a1b0c35a868f021e2aa200ac6c70312063481283390f161d4c47388e510f220ac1b194eb06ca52a413783a115fa35fc6dd868b01fa152c31b811911b2102400a418d954e2e4c9f38645169506265bb816f8d7a36920acd3e91b5104ee18d8c6e80d301a401084b30c09047e04c8da9173e2c046f08dbf190a2a3c13a8339264611d443b882b06cd04260ef8cfa81f7332459e809d8d723312034c0170712005c06c80690042005c04e81ca81df01a42e440d98e9a1d2421182af2879027638583270a7e1cac19484230e8a50f437382e129820fec1ad835507ea1b240c2849a80d3005c01dc2651ef5008600b83890be601a419b8017004217e401d80e7013210b4036809d018e1d5406b8c6f18f23224564854f2846194c84f40d7819e026407d816f032e035c0ac8d0281af065c2a786090929033e04c8b2d02762e42063cdcd173e2c046f08c850b9a345a04ec42d0132332459e8c2515a603bc649406d81b232fa01dc0170bf21b3c164803b129e033c36186c7018e01b406b8aa10b6a027206bc19709be0ecc0ac8b4480db2dfc2da806c819f1b0c5978b351666047c54c40698be6005c01085f900d2033c1c480618eaa039c06b80d9021231bc63c8c371592153c304819700c21bd42ff8c5482130364216809901ce0ce407d813b021205be5798b030a9e09dca754109813210b406c80fb0eaa065c0ac8d190212340a0acc207087d04fe103839882771d545d18b87155a0426329813e81f70ce46e88af71a162e44077c275040e0a0a06ccd111b8e2e6457d81970c55035e66486b91679033e6e68b9f198a2c046f08c850522065c85c84711a2d01a600b803b071217e41648069019b1b0c063c6b5165101a636386cf0d8601a406385b50d6a2e12063c09d166a2cbc5998a99040e0b5a04ec06d216e2394477882b109602741d78f1d04264fb41ea823f04160aa204ec72309be2d12036cb470c8a2a8a034c6b5172900ee00b80210bf20e2401d405f8e160f0c1e2861b24b1) (q (ReplayFast.packedGroup 6 0x5c01d80150016018c3008035009201741e1802080bb517c07380cd013a017c032805d1b0e1ae46c1405d86f212ac02e8c851bc236a432b8763013501964908dcc80bf17146f1405d8876110200bc015002e002a023c8c1118a1d5c3988dad05e61b6201dc01500161804024801703921c2c0ff87450dce1ba41e182bf003600a407e84c10c82077201cc10b06b500d600a86030069008638883c500420d1430d82110e5a0f7c1ab4037a99604a410e838d249e0d0c1f38509008e064a01ac00b0092001c02f81d680431db499e94af0d5207f412f4017842a0122005c0150c06005c00586010042001c1f4814100d230bc1bc8035013a0ebc01c80371b0e315446280fa806f0ebc01b86b9191237941928255080100de1d78c631b3600dc6d54039875e545403e4021802a18042fe80170c0600e4010803b0282026468380e706f200d404e805d00ca361c62a86530aee53aa032c3af0132341c07386f500ca1bd407385b928561ae42d592ea80cb318c2d88daa80bb0ebc1bc8dd91b9a360c6d4807d02b236fc41688310c122314452828d0c7d00ee385876f00b900d6073837917462cb459e8b6f16fa2e445cf86530ec60ce41d7854d25d1008600a86030072005c2cb80150c0600e400b86010bfa172403280150c06005c2fe860100721c2c367802100761b0c01a403b802a180c00b85fd0c0200e438586cf0042172437a825302de099c37a83af0d7a0f646e494c3294e153485b924109a6239c44685d7203a21e404183208043172401d802100cb1a3413f403b96d61ad45b440218dea094c5c98b2717162ddca5385c109a6135c8468f1d28c2181c1518dbd0f3900765d18b3d16de2e7c58e817b174a1d549854017802a0394005c0150c020fa43018107000e30bca2f800b1a32342c6498c3719da33ec5e68d1b0cae153425587630eae021a005c0150c0617f40839401002e0fa4003860128be03340af81b700160a6c032831128be30bc46288e1105a208c00e839705ee008401d8e39054a322490f8c788017005430185fd020e500400b83e9000e1804a2f80cd0252057c0db874906b609547d2800b00cb1d5c6cd8d6f1b5a0bcc2558e0a80170c44a2f8c2f118a237c470882d103a208c1cb82f7003a0084005803b983a53ac5da4021985e238485488dd10f62f0c010941a807319943b6871b00d653cc2d386b280431d5c65f8cbb1996153481d86390071007604f8cca802f0fa40108015000e180c00e806900c60e543008c2f007613a400b8449098a047c03383af06f2231446e882d10f601f407694eb00ca53ac0368dab1d4e1b2a04fcc8b29d6379203ecc8529d63782034d3f328e9019e1d7837917462cb45b78b7d17222e940588763067215341d4401789d230bc25a8017013a020423f83d31a0e0baa031c5fd0029007600a83950c02180c01080070bfa0fa4233803b0052009c00e874112c61a7c03182ff04ca1772031c3951d223f14a2f82990199017621180a50f3900861ca80150c061c2c08380ab01b2009c00e89e900f2007e1709446802b005400f805d03f2008202ec4490aa20e3405c835880430fa40338007085a30bc01085ff02121d5c034822d00c60a7c02e86ef00fa2bdc5698b03159215341bf407d885a092c07686ef06721d5c0fd88e1105a208c036854d032e4c842838d1880db53ac6e8406380ce005400f80210bfe14a403181cb08920e4c06982650256048c89f817109e60e7c17880f90b4101a63ab800717462cb45c887630a9a01a2031c00702121d5c036842d185e0be4116817500c61bcc03e809f045230da04fc7570cb501f637987571926081ca0d4021802a007c29480210c09018e003863c8043005400f812f22be15540338007004201741698063001204b4214841d07d612ec0b9802a80c7001c216852e8043018c33f830c803f005400f804906ee154200fc01503f200542248021267e1c44318801f009215440f2856a803f0054010933f0c62181c4e88711003e0e541e8822701760c141858efb000e10b424b809f282a258c03e8d80813f005401089d1003e1812010c021009200542a88333102a008400a801f019e1812010c01f002a1dbc1ca8067185e001c2168109013e17ec118806d0042035c08c8061007601740748af715922c142a683390ec61bbc98e40e984620e54087813f0b9603a208cc007072a07d414d82f9023218f2010c395192629345698021040e045c14482391e45027e00f860500ce005422484c5000e0e5400f876f21fe188c880828b09ba02e408f809f02761c3c392864e827714c46d3409f800e07d414d945f013e03341168175054a3f8c7b68ef31fca1754253411f995a332459e8c251976332c13a84ab1f85019e00a876f08460c14a23401f8be600542fc8449003e4cfc388863100ce0e541e8819101760c1439585ff189903be2168c9315a64fe465f406783ca1ca200fc0150ede07d42aa945d003e012403385ff023e08dc0a18147000e04ec0778aad16061ae458040ef829e03bc0a7818d033e2fbc60f8c1d031230320cfc5c5054a1ae46c38dd1032e4bfa0c6cd831bc237346f1838504ea12ac7dd414f82f62e445d2814f163904ee6568cc9167a30945698cbb1996331409d8bc2831309d4255839c829f065c26d41478aa201243b780670aaa4f9c2c6844b08a2) (ReplayFast.packedGroup 6 0x60c2f8801106f206140e58f271cbe07c47d686b906ea2c0c68c8ddb0a22148c03840358046000c005833f00b227ec0d585f5008a098c01a4045808a495202cc00b0e160f24a23833501e21c9a01ac00b067e543c06d86ed00f21e5c2f64023800617d4019800b067e000c01a814504d20994011908303560e943a89281079610942f983c90f2e01640cd805f0c5a1caa02fc7130c95016600583c904ca0e541a987291f5a428c028d581031501265d28b7d155a2d445cc8787096d00ce2f880028047000c2fa800b067e000c01a81450cbe1d4401982bb04d209842f985f10342099486c83cb01421c2c01189f10756530425e804906a6048c04082311f8a3e54781900b20063dcc0dd869715f101267bc91f1072a05fc936803b8c360dd201ac00b24aa101483440238e160bf2008cba50f0e018a001c00b067e000c1e589e904aa008c01a803b0022001c301860100b20b840248d05072a524404090071ef23d3c028811329ae29f4136858080b3000c01d800b067e27a4011825d015e43641e583ad0346074c01582ed066202a423d80590a0611649e14059909e072a028cd831b9a12ac6f14049a8d60b8402481cb267e1c44a4a86328093186c11180f28023097400580af067e27ec18e81a30f2e00ac06d8403002100ee01a800b000613ec0cc40358bfa000a011c00b067e000c4f4826509f625b2010c3b505b20c5c6c5400387d20124089800b004217ec2ff8051067e185c02f800728da008c01a834900b20c248348395030a048c095802b1cbe0b8c0e585370836000c24d4023974a2e7c5be8aad16a22e1c0ce86ef076e008a01ac021001617fc024833f0c2e014402f800728da17ec1848113006a13dc11581a500520adc1219069007606140318e5f1f5a0cd407880e303d60dd42ed406396fa2e1c0ce802280bf002c38582bd2a4e27741ca805d824604ac01540518042002c2ff80510ca20182028c00b004217fc2fd833f0092185c184811309f6001ca36829f076213dc1158d07251e090c0df9069080e13cc0c1818500a20a547de8fad02d618cc02e8adb1a06342c68886090ecd0176947822b00ca21144248879114a19642a98d9b1b2a07546d14051974a2c746708b7c80930fa4005925500420cfc2fd804900a2023402e83ad1dd60f240d790290da2009c563801680bb0144024800b24aa008402cc2e1102a072a028c00b0092495401b824309f600d2024c00b00423de41ca9255067e194413084fb20fe031414f93b307921b4439790a320aa062a010c3e9004100ee005833f0c2e0c243b690690f6e0e54091812b0a061d44830802924163d641d84035867e018c83f402180160cfc0108035065600ec30b812f02460d2415a802b0c0a012402881cb0c2e0ab429f821900a6117432780cb0302113c24d40538f321e6c1614051a8a210c429383f30a7e1e5c3cc872b0c9e148417a404982460cac13283f88077002c01080350656495412e80490c0a030ca45925504ba0cac30280c3067e497401d884f083a02a401587290e5e05242a1847a8077181401d833f299e132402880a928923b6a028c7970e5101260058035067e497492a81cb2326213c054403b856a120c02c4035804200d40978605004200d4097800b067e185c01d83b10052090c83492150306061427080490012118407f40498a7e1614327403b80160cfc01a86170e16511c7de8fad01be0df201ac00b24aa3ecca07805f00ba00eca0080490c0a014c56d8ced1a3230dc5e68035011609d477640498bf2014201dc00b24aa017402f940f1f661c2c01d80490c0a014c1d58adb19da346461b8bcd1a06342c688808b04ea18242a48ef104664172031c0c50ad1014602e805f00164954a078fb3067e018c7de8fad0076420c26281af0c5e421c231905507920fbc02880771a5631245ef8d611a9e111c6b1403b8016018c92a870b007501465768ac900a22c0a031c33f288e018c77583c907de1cba031d08124a9014e02e822b00be002c92a8255067e17e402983151f7a018c1d68037032a06bc01380b528be51b4032904100ce21143998af715de534c582405184ea0142033d46d28be019482088450e662064445806705be022c2538d75226a35f2031c00b00a6495412184fb28d1014e00585f900ba017c92a940f1f66018c01b80530e5e1c4c62c80eb02cd019e60f8c0d205e2fba032cd8b07ae2af41038c1280c7002c2fc9255067e090ca239083058203142b480bb01921c640298f3480bf002c92a940f04aa0cfc02e822b163a2ab45c88b6f16a22e1c5d1808b0df2017c5cc85f916fa018c1d68eeb035e18bc013908708c22d8c20584431e09018e5be8b1d16de1be45c3825505460b7440d887b211218bc5b1405f8a9e081c3049343032a0eb415182dd062e0f5a02ec4fb000d00ee01d8049a89a00da01dc0df00dd00de19f83ad1dd615a201acced1a3612ac685402180160cfc1ca90691ef2185c0108265055a0b8439783cb0c36072a010c00b072a41a419f8f790c2e090c0258e8907621c2c4f88599208e1c9a00bc2452421005612e8263069a1462005c0150bee005400580170c0600da00bc0150c06002c00b80490db6150c29984a4802f00d403180150c0200ec00b8021163a2fbc5fd8c0d183e28e460c854d095610442b786b910ee307485484148043)))) (q (q (ReplayFast.packedGroup 6 0x51fc118833d04aa512c3b887510cca096ca07813904d62c6cabc81ad008238f40478053142e280c5058a0906320a94010405d8bb2007a02cc33d2516512c3b585f30bf215fc0278711005100e601c83350995014ea7d8157147e1ac451d401f801a000c19e87710ea2002c0298009048a007c02c860500a2046c4f5805b0036127c0e5405b8e161034375401f80061dc40048245001a0cf43a8800b28fe17cc2bf911f003e19ba028d18b00a1006e88f8439003619ba029c00d00061dc400583cf0bf200241228059079a189416780cb05da151407080530c9d007e1e6801e80b31a4c13595470082466c03440518ffe0bb2022cb0f152e2c4450d835f163900e605c947280534cf408883cf20ce18ca00fc66b0e160fec375400d80060cf43b887512512198c6b4801f000651fc19e87710ea200b492e86610cbe4a24004867f04d200648cd815101fe00d41e6800d1f5a0cd407180f103d600a2006c2310e5e4dd400680d508f1006608e8075017a03ac00c403596aa2a745ab8a2306be2d8a016c57f0cfe305a00fc003067a1dc43a892890bf2197c0018771067a497433080090cfe09a400f919b02a203fc2fd940f0053001c0d3401f823a01d405e8541003327ac24c400b80060f1c001833d06b6090c6d3800b00060cf400f835a8017000c1e3850d0013000ca3f8c168007002c19f80030ede002400c83bf13d200a41e4802d015e0974090920b006a1344049833105d900ce0b086ec805b002c19f8003001217f40cc836b005217dc301815509821baa014c00300120064005833f224e0efc4f481290ede090c01480af05ca0484013855f006602da014c0090016000c00c833f224e17f4a3583bf13d2090c094876f005206643a5855f0ac200e425c84e508b601040168033a23a071a016c18b043611dc26884532a2201a2014c33f224e04a43b78751202a43fca3581990cbe116c0e3821b09a2547200cc00b00120cfc014801903a20eb200cc0610012002c001876f005204c4158817d067e016c905812516810026001876f00160cfc00480190aba18a41df802d075a06ac02280330c4e167c90581e080670cac92a825d0065011619f83951eee41a47bc85a924160e9a016c00b00061dbc00c8629077e1574004833f056200b419580330b3e482c02e40338ede0cfc05f8525005500b619f8751072a3de48cb905e80330024001800b067e00b41df83ad1dd6185c9d983c9035e3de400c839508920b3c06582ed012a0192016c0090066000c3b7800b067e0ac4156802d008a0cac097805d02fa4d4c905911f0b3e1344028906905ca181429e84f480a305e405b4045805a002c00482ad05620ad4001876f067e465c1e58449059e032c1df8091072a05f4834826507d202dc00b402d8016002415682b1056a00cc001876f067e495492e826305ca00a41e58449274e011488f84e50ac2053425d917b005a10da022d15f0c0a00de36884f4805b49742ff84c922bd00a600580511ef10026001876f00160cfc0338009075a00b42ae81ab0052189c2ce90688053002c19f80030ede00b42ae875100120eb40d586290052495401b8693267e005a01bc0f5074900b6005833f00123bac1d680030ede142c3cd802c8053002c004800308e60cfc30b8039006d0026001800b06120f2403582c10012094499f871128ca4f0a004c00b00060f2c3b783c900d6494c92a8067077e00cc1608045030a05e40c1825100521edc184805928ca01b4004861b09410026001876f00160cfc004820d01fd01b6929921505810166003822b0ede1e742d0935d0c361a0c0d283790092016406e86b91bb501ae00580030e16142a01cc65f007101a600480ff24060222033c0030ede002c19f8061077e0eb41ca90691ef2012c30b810107da155c2ce406180061dbc005804500a30efc1ca4045867e41a47bc804b048605f474487510b3a197c3c840338006002c0568032806b079c2cf40338066000c00580cf0bf20cfc1ca867900c241a47bc825d04c605f41f681370b4a27ec25d40338006002c06790ff067e17c4294870b072a0ee47bc402da0524ecc2d1400380160efc001402384f628d45c385b71731004655e82591601000e00185f7000617d41f48023006a001c019801104aa0114016806906f201442e286b90f0e2c0c68c80f71bb5019674581cd0315014658081f11a2e378c1db80508023000c2fa800b20d20e5492a81230256004400183cb067e092415883ab0056145c0b182cf05e205a439587970f36100c2f74011800617d400840518f0e4512008c0510eda008c01a8011008a002c001833f0d2603f41e58139210643641e4933f0e2217a42e9844500c7186c251405980ce3762028c023002201140058003067e01641e5813902ba01441e4862d00160cfc0118011000600d400390d9079604e40ae804500b209542f88051005a2664032816c80a317c41e5835300c63eb47da83c900a1019e0d2822b1602345c26a8de280c70d4c2f88693067e03f4031818b0396019617d807307f9018e1198187083d017e4228064805b06740164059872a0f72016cba516de2e7c5be8b87265e00b2022c5f300050046005833f20d249541ca812b024600443b6933f0e22140c3a8902b075a0c243554011aa1a00d4003822b00460694005925502261edc0019069072a) (q (ReplayFast.packedGroup 6 0x140008009047235a2002c0010016000c19e933b049a35a2000c00b00061dc419e8001079e0f34224800506a60e0c0a98679267615542ff824700220b1c2ce82650cde482c16793bb05da1e6c2c840058002003436480050006002c3b8800f0b2600fc0268449099a18d4251400f80020034364800300161124007827308be1a0c34492fb0f61003e000800d0d9200140058003079e49cc22484c3001e4b9c302400f80060f3411c82c728f6002c31191f707e2417c341400d800a000400580030ee2155409a8143001a17fc124400d800651ec00585f90462001422485f300020f3c1e6811304b600342ff94ff1636003cac08007043e0804793801c801f000c005833d2676003400091f7227e072c31a879f20bd003600a80018016000c3b8833d001a00041ad826304ba003c1e783cd089200840118605274e007c88f8033006d00861b58473003f00ac00f80a2801f0004001876b00160dc4311833d06b60974131905f01450006006800328fe002c12d8009004600041bc800f000a001c0d2838f185e00a2007c6930006002c1e692b7089251fc311876b07e2168422f853f0c9e428ca9b4005836a000a000c0090016000ca3f825b001a008400784730bea4664a0786fb000a517c0008049089a011c02f40218be20082014c0ef00b20122011c08506e21daa007c00f000500860018009001f002c36f801f050900360068003001e002a00fc4b1079e06c2007c33d06b6003c92e85550be64cec3b8915f223e005c0fa84b103c500360058003067a4cec0048247001a09ac027915e801b002c2aa8003067a4ceca3f802c8017000c1e3800b00061dc419e800d00960d4c00f81370cf204141f4810c803f0d4c02583cd0ee20cf40938d9725ae09041e785f3267e0c0c83385f90c650036001833d21f60fa400f80290016000c3b8833d0042008c2fa800d036a103a006c0210016007c0148023000608e43b8800d232a0254063402380061dc419e86050236008c1e785e2804704ec2f38248804300a4005801f0472000ca3d8771067a4244011802104e613ec2fa840e8043000ca3d8231079a002c3b8833d266e05440108fbd066a03c42fa80391db200d406e80051aad008e00187710016007c11c9091005200bc01e800b0d921384001947b079a1dc419e8593081e00fc08d802113d60cd40788022807b016c0e4402f8016000c3b8833d005e063c20c402f803e00a4001833d0ee2002c11c909128f61b241e6860500b65044344811b009a481401781370352186a014c5d90006007c0058771067a0f3c2fd85f10c4a0f34014840f288e072419880ca8053000c3b88625079a0f3c00f800b067a00c41c185fb0052032c2a28689005f481439791e906e900a60268688803f17fc001877100160cf400880290bf217cc28e947b002a007a014c135049215e40a1401f985e2c6c00381f7087a040c3aa825b046200a40778bcd15b62d441cc8d0b04b2065c7ae4015824e1c02008c135024e036c30f400d8cbe00bc053400b80060f1c005800328fe1dc419e800d0e96004400f876b06b601442fd823106e217fc2fa808103ea38f400a83cd0ee20f3c019808f142a286435e8a0280670b9c04a84ca803f004400680030bf6007c99f83cf0a36523200fc00d0022007c01980090d2604e42fa8566806717fc008401f800651fc006874b001650f400885fb04620f343b8833d053e17fc4b1815100124b5c08e84190bea07d41b88435003e13cc276808f1db2283200fc3cd086a0f3c368807714c628345328a6d149613e45304011801a1d2c001877100221dac00ac36f08a90046006874b00061dc419e80110ed60d6c00f8589002a1812011c49b0395007e001833d00220d6c92e800d0e96002c3b885f10046007c31289eb00a2072c29f849a8047000c006833d0b120d6a008c00d0e96002c001947f0ee20cf40198053004601742b1943d000e113400882552a8e010402b4011800651fc019805300460204006874b001650f458d80070462072c01e800100222a3c51a86b9152500461bc8055040609c47928f83022e004202ec0330046014c001947f001a1d2c005943d000e13fc0fb8055013a016635c80d68047014c019800328fe00343a5800b067a15642ab855b287a30bc58d805d281e01840118059000e07dc21e8755020616dca0e8d0280c32c6c61781b30462096c0478417000e07dc2438ada8083466c00cc041003101763da800280b30ae48944053801a014c0a2800880a700cc302800d0ab615643a581db0d0500ce0068003067a17c42fc803300a60d6a019c00b001a00cc0038003067a1dc4006874b0bf21a0c134940f0c4a27ac1e683cf0196151402c95130ffe00ea02cc0030ee20cf4902807b085d014e349860a806717c43a58032808b1d2c19e8419061e0a1a014d3f9090d007e8c280d0801b000c19e801f001a512c94580090bf601143b582630e2217d401440458006007c00687710bf651fc1e6933f079e17d401c400d803e0034001833d0ee21d44005947f00120914022876b04c601442fa8053212e005c1b0911f039614dc24d40538cd6044401540458d2613ec3374021810208c414a8a21008a3e0c7c682cb1f1d007e001833d0ee21d4400f8009267e00843b58263022a3e7c24840218006007c1e7933f001a002402c805d0102) (ReplayFast.packedGroup 4 0x20401d908713fe03fc0ad400b8006001400082610ee20cf4a5f86fe80130d4c13082650ee20cf436f859d060e01fc0188044800f000c1e380050002000c3b886030e1617dc3ce944725720302002c003078e0004001833d06b6249c3b88005000e0f3423582e9066217dc6d3814302ca11243064007800217dc0008003067a0d6c0928131000a036c007800b06d6028c1598097008500160008003067a0d6c089892728f641dc002800d0c06001c00785f70022517c226831100120db2008c3110039003e0008003067a11ba003c007001b000400187710c0617dc0e4400b8006000419e892706b604941aa87710ea203442b381cb2416127c24c80eb235d00162fe800180060f1c1f4800100060a04002400996360de446f88b3088204f2002c3e900060f3419e8001070e1dc40029335025e048c095835504ca4b5c12e838306c205dc005800d0bea0022006c00100061dc419e8387079a4b5c1c18177039e0fdc88f801680171c2ca2392b900f1001600183cd00020f3c3b8800b000a046c0e580cb0c6a01cc1ba40058016000c1e08771067a001409c8693001a159c27d8016801b000415080028017000c00083cd070e1dc419e800504d24b5c130814b0dfd002629381ce800b000c059800180060f1c00180010e2206e2000c0012096))) (q (ReplayFast.packedGroup 3 0x94013869b02720f3c6d3860100a246140e5861b093647d48fe8464801b002c0018001000a001c1e69077067a17dc300800d04c609746d38051001e0f3c22482cf175a032a007c77106c2003c8e281ce801f1dc41b0801101a2003a008c7710036003e31a849a801b000430085f70016000ca3f8005000e17f41e690770ee20cf4349801701fa159c1e78449001a018c266400da31653142cd400b8002000c00283cd20ee002c1e7800d1812054c224867f0196003c08e87ff2a25003e03184ae801b000c19e8771000241dc00286010bfa003c00585f704ca1daca3f83cd007247f41b889eb0019003e0098018801b) (q (ReplayFast.packedGroup 2 0x2002c007000a000c00090770ee20cf41e692d7001604941a98d97079e1124004825d1b4e076416782ec8013002c000813300061dc419e80090a4e00141e692d706a60f3c09290771b2e0e0c09891b50b2a08240e54009800600140058001024a41dc004400b800600040028007079a41dc3b8800b001a) (ReplayFast.packedGroup 0 0x134107d2000c1e380050c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36202 : (runProg 6 (evenMask 217) (s36202,get4 s36202 0) p36202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h52 h64 h69 h84 h90 h94 h95 h108 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s36202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R Z7749 u28 28),(R u1 Z4 1)⟩,⟨Z768,Z4714,Z768,Z768⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6309 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4871,Z943,Z943⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6825 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5621,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),(R Z6996 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z583,Z4378,Z583,Z583⟩,⟨(R u95 Z1386 95),(R Z5158 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7400,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z4755 u84 84),Z798,Z798⟩,⟨Z1744,Z5419,Z1744,Z1744⟩,⟨Z2432,Z6717,Z2432,Z2432⟩⟩,⟨⟨(R Z298 u69 69),Z3759,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u52 Z989 52),(R Z4912 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5527,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2656,(R Z6870 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z467,Z4022,Z467,Z467⟩,⟨(R Z1205 u56 56),(R Z5091 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,Z5655,Z2024,Z2024⟩,⟨(R u127 Z2866 127),Z7069,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z626,Z4470,Z626,Z626⟩,⟨(R Z1471 u31 31),(R Z5183 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2237 u108 108),Z5770,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,(R Z7491 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z4801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5447,Z1771,Z1771⟩,⟨(R (R Z2477 u46 46) u64 64),Z6750,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z4954,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1919 u69 69),Z5572,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 Z2680 52),(R Z6897 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5116 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2074,Z5675,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z7203,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z658,Z4530,Z658,Z658⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5231,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2254,Z5809,Z2254,Z2254⟩,⟨Z3373,(R Z7584 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z899 90),Z4840,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3841,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z4993,Z1103,Z1103⟩,⟨(R Z1949 u46 46),Z5599,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2758,Z6934,Z2758,Z2758⟩⟩,⟨⟨Z547,Z4214,Z547,Z547⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5134 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u121 Z2125 121),Z5700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z7296,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4603,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1638 95),Z5258,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u110 Z2323 110),Z5855,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3427,(R Z7639 u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z7759 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z777,Z4737,Z777,Z777⟩,⟨Z1717,Z5287,Z1717,Z1717⟩,⟨Z2402,(R Z6435 u108 108),Z2402,Z2402⟩⟩,⟨⟨Z263,Z3733,Z263,Z263⟩,⟨(R Z967 u84 84),Z4887,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1835 52),Z5501,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6840 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3939,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5060 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5628,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),Z7017,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z593,Z4403,Z593,Z593⟩,⟨(R u90 Z1424 90),(R Z5165 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2200,Z5748,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7419 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R Z4759 u84 84),Z803,Z803⟩,⟨Z1753,Z5432,Z1753,Z1753⟩,⟨(R u127 Z2439 127),Z6724,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3764,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R Z4916 u84 84),Z1046,Z1046⟩,⟨Z1877,Z5536,Z1877,Z1877⟩,⟨(R Z2660 u116 116),Z6884,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u90 Z478 90),Z4034,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u120 Z1212 120),(R Z5097 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2053 u56 56),Z5659,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z7133 u28 28) u108 108),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z638,Z4486,Z638,Z638⟩,⟨(R u95 Z1485 95),Z5211,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨Z3325,Z7498,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4811,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨(R u110 Z2484 110),(R Z6760 u108 108),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u71 Z332 71),Z3809,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨(R Z1923 u69 69),Z5579,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R u52 Z2689 52) u56 56),Z6902,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨Z520,(R Z4146 u84 84),Z520,Z520⟩,⟨(R u121 Z1279 121),(R Z5120 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7223 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4545,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5242,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2258,Z5823,Z2258,Z2258⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z162,Z3677,Z162,Z162⟩,⟨(R u90 Z910 90),Z4844,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1819,Z5475,Z1819,Z1819⟩,⟨(R u121 Z2548 121),(R Z6802 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),Z4997,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6955 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z553,Z4238,Z553,Z553⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5142 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R Z7322 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨Z2334,Z5987,Z2334,Z2334⟩,⟨Z3441,Z7668,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R Z7804 u108 108),(R u1 Z16 1)⟩,⟨Z783,Z4741,Z783,Z783⟩,⟨Z1729,Z5294,Z1729,Z1729⟩,⟨(R Z2422 u63 63),(R Z6639 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,⟨Z973,Z4894,Z973,Z973⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,⟨(R u52 Z2620 52),(R (R Z6844 u28 28) u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z436,Z3982,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5064 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7038,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4430,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u90 Z1436 90),(R Z5170 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2226,Z5756,Z2226,Z2226⟩,⟨(R u62 Z3192 62),(R Z7446 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,(R Z4763 u84 84),Z807,Z807⟩,⟨Z1759,Z5436,Z1759,Z1759⟩,⟨(R u127 Z2446 127),Z6735,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z4924,Z1054,Z1054⟩,⟨Z1895,Z5544,Z1895,Z1895⟩,⟨(R Z2664 u116 116),Z6888,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4074,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u120 Z1224 120),(R Z5103 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2061,Z5665,Z2061,Z2061⟩,⟨(R u57 Z2935 57),(R Z7154 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z649 u69 69),Z4491,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u62 Z1509 62),Z5216,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2246,Z5794,Z2246,Z2246⟩,⟨Z3341,(R Z7542 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u65 Z856 65),Z4828,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,Z5459,Z1793,Z1793⟩,⟨Z2507,(R Z6775 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z4973,Z1082,Z1082⟩,⟨Z1928,Z5589,Z1928,Z1928⟩,⟨Z2726,Z6906,Z2726,Z2726⟩⟩,⟨⟨Z529,(R Z4162 u84 84),Z529,Z529⟩,⟨(R u90 Z1322 90),(R Z5125 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2099 57),Z5687,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7265,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u110 Z685 110),Z4562,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u95 Z1600 95),Z5248,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2262,Z5830,Z2262,Z2262⟩,⟨Z3390,Z7612,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z166,Z3692,Z166,Z166⟩,⟨Z922,Z4859,Z922,Z922⟩,⟨Z1823,Z5481,Z1823,Z1823⟩,⟨Z2560,Z6810,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5019,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 Z1965 110),Z5609,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u62 Z2780 62),Z6968,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨(R u95 Z1373 95),(R Z5148 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2159 u46 46),Z5718,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7347,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4655,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6043,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3449,(R Z7708 u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7823 u108 108),(R u65 Z21 65)⟩,⟨Z791,Z4749,Z791,Z791⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R Z2426 u63 63),(R Z6699 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z3754,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u52 Z980 52),(R Z4907 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5523,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2633,(R Z6859 u108 108),Z2633,Z2633⟩⟩,⟨⟨Z458,Z4006,Z458,Z458⟩,⟨Z1193,(R Z5068 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z5645,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7054,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z620,Z4450,Z620,Z620⟩,⟨Z1455,(R Z5176 u84 84),Z1455,Z1455⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7470 u108 108),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4774,Z811,Z811⟩,⟨Z1763,Z5443,Z1763,Z1763⟩,⟨Z2461,Z6741,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z320 71),Z3795,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,Z4931,Z1062,Z1062⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u52 Z2670 52),Z6893,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z493,Z4090,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5110 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,Z5670,Z2069,Z2069⟩,⟨(R u57 Z2941 57),(R Z7178 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z653,Z4507,Z653,Z653⟩,⟨(R u62 Z1520 62),Z5223,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2250,Z5800,Z2250,Z2250⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z877,Z4832,Z877,Z877⟩,⟨Z1803,Z5465,Z1803,Z1803⟩,⟨(R u57 Z2522 57),(R Z6783 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3835,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1098,Z4986,Z1098,Z1098⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2741,Z6925,Z2741,Z2741⟩⟩,⟨⟨Z543,(R Z4182 u84 84),Z543,Z543⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5130 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z7283 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u110 Z696 110),Z4582,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5252,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2318 u46 46),Z5841,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z935,Z4863,Z935,Z935⟩,⟨Z1827,Z5486,Z1827,Z1827⟩,⟨(R u52 Z2572 52),Z6815,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5037,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5613,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R Z6982 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z575,Z4350,Z575,Z575⟩,⟨(R u95 Z1379 95),(R Z5152 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u110 Z2169 110),Z5730,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3071,Z7378,Z3071,Z3071⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4686,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1695 65),Z5273,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6219 u108 108),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3455,(R Z7741 u28 28),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R (R Z7750 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z770,(R Z4733 u84 84),Z770,Z770⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6311 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4874,Z958,Z958⟩,⟨(R u52 Z1832 52),Z5495,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6829 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5049,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5623,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z6997 u28 28) u108 108),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z584,Z4382,Z584,Z584⟩,⟨Z1391,(R Z5159 u84 84),Z1391,Z1391⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7407 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R Z4756 u84 84),Z799,Z799⟩,⟨Z1746,Z5425,Z1746,Z1746⟩,⟨(R u127 Z2433 127),Z6718,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3760,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z4913 u84 84),Z1023,Z1023⟩,⟨(R (R Z1870 u108 108) u116 116),Z5528,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2657,(R Z6874 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u90 Z469 90),Z4026,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1206 u56 56),(R Z5092 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,Z5656,Z2030,Z2030⟩,⟨(R u127 Z2868 127),(R Z7072 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z631,Z4474,Z631,Z631⟩,⟨Z1472,(R Z5185 u84 84),Z1472,Z1472⟩,⟨(R Z2238 u108 108),Z5772,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z4803,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨(R (R Z2478 u46 46) u64 64),Z6753,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3805,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),Z4959,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1920 u69 69),Z5573,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2681 52),Z6898,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z517,(R Z4130 u84 84),Z517,Z517⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5117 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u120 Z2075 120),Z5676,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2948 57),Z7204,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z663,Z4534,Z663,Z663⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5233,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2255,Z5812,Z2255,Z2255⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u90 Z907 90),Z4841,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1816,Z5471,Z1816,Z1816⟩,⟨(R u121 Z2542 121),Z6795,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨(R Z1950 u46 46),Z5600,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2761,(R Z6936 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z548,Z4222,Z548,Z548⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5136 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2126 121),Z5703,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7297 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4614,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),Z5259,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u110 Z2325 110),Z5858,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3428,(R Z7646 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R (R Z7765 u28 28) u108 108),(R u1 Z13 1)⟩,⟨Z778,Z4738,Z778,Z778⟩,⟨Z1723,Z5288,Z1723,Z1723⟩,⟨Z2403,Z6469,Z2403,Z2403⟩⟩,⟨⟨Z267,Z3735,Z267,Z267⟩,⟨(R Z968 u84 84),Z4889,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,Z5504,Z1836,Z1836⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3955,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5061 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u7 Z1997 7),Z5630,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7018 u108 108),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4414,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1426,(R Z5166 u84 84),Z1426,Z1426⟩,⟨Z2207,Z5753,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,(R Z4760 u84 84),Z804,Z804⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨(R u127 Z2441 127),(R Z6727 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3773,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z4917 u84 84),Z1049,Z1049⟩,⟨Z1879,Z5537,Z1879,Z1879⟩,⟨(R Z2661 u116 116),Z6885,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u90 Z480 90),Z4042,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u120 Z1217 120),(R Z5098 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2055 u56 56),Z5661,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7145,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z644,Z4487,Z644,Z644⟩,⟨(R u95 Z1487 95),Z5212,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨Z3326,(R Z7508 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z4814,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5455,Z1790,Z1790⟩,⟨Z2489,Z6764,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3818,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z4966,Z1077,Z1077⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R u52 Z2690 52),Z6903,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z522,(R Z4150 u84 84),Z522,Z522⟩,⟨(R u121 Z1280 121),(R Z5121 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7227,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4546,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5243,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2259,Z5824,Z2259,Z2259⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R Z913 u84 84),Z4845,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z5476,Z1820,Z1820⟩,⟨(R u121 Z2550 121),Z6803,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4998,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),Z5604,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6960,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z555,Z4246,Z555,Z555⟩,⟨Z1369,(R Z5143 u84 84),Z1369,Z1369⟩,⟨Z2145,Z5711,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4634,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5263,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6029,Z2336,Z2336⟩,⟨Z3443,(R Z7691 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R Z7808 u108 108),(R u1 Z17 1)⟩,⟨Z785,Z4744,Z785,Z785⟩,⟨Z1730,Z5296,Z1730,Z1730⟩,⟨Z2423,(R Z6659 u108 108),Z2423,Z2423⟩⟩,⟨⟨Z287,Z3741,Z287,Z287⟩,⟨(R u52 Z974 52),Z4896,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1848,Z5519,Z1848,Z1848⟩,⟨(R u52 Z2623 52),(R Z6847 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z440,Z3990,Z440,Z440⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5065 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2013 71),Z5638,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2857 120),Z7040,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z598 u108 108),Z4434,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1439,(R Z5172 u84 84),Z1439,Z1439⟩,⟨Z2228,Z5757,Z2228,Z2228⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z7447 u28 28),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R Z4764 u84 84),Z808,Z808⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨Z2449,Z6737,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z316 7),Z3780,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z4925,Z1056,Z1056⟩,⟨Z1896,Z5549,Z1896,Z1896⟩,⟨Z2665,Z6889,Z2665,Z2665⟩⟩,⟨⟨(R u90 Z485 90),Z4078,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u120 Z1228 120),(R Z5106 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2062 120),Z5666,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2936 57),Z7158,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4494,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1510 62),Z5218,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨Z3351,Z7547,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z4829,Z859,Z859⟩,⟨Z1796,Z5460,Z1796,Z1796⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1084,Z4977,Z1084,Z1084⟩,⟨Z1930,Z5590,Z1930,Z1930⟩,⟨Z2729,Z6910,Z2729,Z2729⟩⟩,⟨⟨Z535,(R Z4166 u84 84),Z535,Z535⟩,⟨(R u90 Z1328 90),(R Z5127 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2102 57),Z5688,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7268 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u110 Z687 110),Z4566,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨Z3412,Z7613,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z185,Z3694,Z185,Z185⟩,⟨Z924,Z4860,Z924,Z924⟩,⟨(R u52 Z1824 52),Z5482,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2561 52),Z6811,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨(R u110 Z1968 110),Z5610,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u62 Z2781 62),(R Z6972 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4334,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1375,(R Z5149 u84 84),Z1375,Z1375⟩,⟨(R Z2161 u46 46),Z5719,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3058 121),(R (R Z7358 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5269,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6087 u108 108),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3451,Z7713,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R Z7827 u108 108),(R u65 Z22 65)⟩,⟨Z795,(R Z4751 u84 84),Z795,Z795⟩,⟨Z1739,Z5303,Z1739,Z1739⟩,⟨(R Z2427 u63 63),Z6713,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z295 u69 69),Z3756,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z982,(R Z4908 u84 84),Z982,Z982⟩,⟨(R Z1866 u108 108),Z5524,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨(R Z461 u26 26),Z4010,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1194,(R Z5069 u84 84),Z1194,Z1194⟩,⟨(R u71 Z2021 71),Z5648,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2862 127),Z7055,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z621,Z4451,Z621,Z621⟩,⟨Z1464,(R Z5178 u84 84),Z1464,Z1464⟩,⟨Z2234,Z5766,Z2234,Z2234⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7483 u108 108),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),Z4775,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,Z5444,Z1764,Z1764⟩,⟨Z2463,Z6743,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z321 71),Z3799,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z4933,Z1064,Z1064⟩,⟨Z1908,Z5564,Z1908,Z1908⟩,⟨(R u52 Z2674 52),Z6894,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,⟨(R u57 Z1250 57),(R Z5111 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2070 120),Z5672,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2943 57),(R Z7192 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z654,Z4514,Z654,Z654⟩,⟨(R u95 Z1581 95),Z5228,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2251,Z5802,Z2251,Z2251⟩,⟨Z3357,Z7572,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u26 26),Z4836,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1808,Z5466,Z1808,Z1808⟩,⟨Z2530,Z6786,Z2530,Z2530⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1100,Z4989,Z1100,Z1100⟩,⟨Z1940,Z5594,Z1940,Z1940⟩,⟨Z2743,(R Z6928 u108 108),Z2743,Z2743⟩⟩,⟨⟨Z544,Z4194,Z544,Z544⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5131 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5694,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7287 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4590,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5253,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2319 u46 46),Z5845,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3422,(R Z7623 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3710,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z938,Z4866,Z938,Z938⟩,⟨(R u52 Z1828 52),Z5488,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2576 52),Z6818,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z6988 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z577,Z4351,Z577,Z577⟩,⟨Z1381,(R Z5153 u84 84),Z1381,Z1381⟩,⟨Z2171,Z5734,Z2171,Z2171⟩,⟨(R u52 Z3079 52),(R Z7379 u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z749 71),Z4695,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6279 u108 108),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z7754 u28 28),(R u1 Z6 1)⟩,⟨Z771,Z4734,Z771,Z771⟩,⟨Z1706,Z5285,Z1706,Z1706⟩,⟨(R u110 Z2396 110),(R Z6333 u108 108),(R u110 Z2396 110),(R u110 Z2396 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),Z4881,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5497,Z1833,Z1833⟩,⟨(R (R Z2610 u116 116) u122 122),Z6832,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3895,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5052,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7009,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z586,Z4386,Z586,Z586⟩,⟨(R u90 Z1421 90),(R Z5160 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2196,Z5743,Z2196,Z2196⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7412,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z801,(R Z4757 u84 84),Z801,Z801⟩,⟨Z1750,Z5429,Z1750,Z1750⟩,⟨(R u127 Z2435 127),Z6719,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3762,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z4914 u84 84),Z1032,Z1032⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2658,Z6875,Z2658,Z2658⟩⟩,⟨⟨(R u90 Z472 90),Z4030,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1207 u56 56),(R Z5095 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R u120 Z2914 120),(R Z7078 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z635,Z4478,Z635,Z635⟩,⟨(R Z1473 u31 31),(R Z5188 u84 84),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2239 u108 108),Z5774,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3321,Z7496,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4804,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5449,Z1787,Z1787⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6754 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3806,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z4960,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1921 u69 69),Z5575,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u52 Z2682 52),Z6900,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z518,(R Z4138 u84 84),Z518,Z518⟩,⟨(R u121 Z1276 121),(R Z5118 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2076 120),Z5678,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2955 121),(R Z7211 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z664,Z4535,Z664,Z664⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5235,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2256,Z5819,Z2256,Z2256⟩,⟨Z3376,(R (R Z7593 u28 28) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z153,Z3670,Z153,Z153⟩,⟨(R u90 Z908 90),Z4842,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨(R u121 Z2544 121),(R Z6796 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨Z1951,Z5601,Z1951,Z1951⟩,⟨Z2764,Z6939,Z2764,Z2764⟩⟩,⟨⟨Z550,Z4226,Z550,Z550⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5138 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2128 121),Z5708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4622,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5260,Z1649,Z1649⟩,⟨(R u110 Z2330 110),Z5864,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3430,(R Z7649 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,Z7798,(R u1 Z14 1)⟩,⟨Z779,Z4739,Z779,Z779⟩,⟨Z1724,Z5290,Z1724,Z1724⟩,⟨Z2405,(R (R Z6555 u28 28) u108 108),Z2405,Z2405⟩⟩,⟨⟨Z268,Z3737,Z268,Z268⟩,⟨Z969,Z4890,Z969,Z969⟩,⟨(R u52 Z1837 52),Z5509,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2618 52),(R Z6842 u28 28),(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u65 Z430 65),Z3974,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5062 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2854 120),Z7019,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z595 u108 108),Z4422,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u90 Z1432 90),(R Z5167 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2210,Z5754,Z2210,Z2210⟩,⟨(R u62 Z3181 62),(R Z7430 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨Z805,(R Z4761 u84 84),Z805,Z805⟩,⟨Z1757,Z5434,Z1757,Z1757⟩,⟨(R u127 Z2443 127),Z6732,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3775,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,(R Z4919 u84 84),Z1051,Z1051⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨(R Z2662 u116 116),Z6886,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z481,(R Z4050 u84 84),Z481,Z481⟩,⟨Z1222,(R Z5100 u84 84),Z1222,Z1222⟩,⟨Z2057,Z5663,Z2057,Z2057⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7148 u108 108),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z646 u69 69),Z4489,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5214,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2244,Z5784,Z2244,Z2244⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z4824,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5456,Z1791,Z1791⟩,⟨(R u110 Z2495 110),(R Z6769 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,⟨Z1079,Z4967,Z1079,Z1079⟩,⟨Z1925,Z5587,Z1925,Z1925⟩,⟨(R (R u52 Z2691 52) u56 56),Z6904,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨Z523,(R Z4154 u84 84),Z523,Z523⟩,⟨(R u90 Z1316 90),(R Z5122 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2089 57),Z5683,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7244 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,Z4554,Z680,Z680⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5245,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2260,Z5826,Z2260,Z2260⟩,⟨Z3386,Z7607,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,⟨Z917,Z4847,Z917,Z917⟩,⟨(R u52 Z1821 52),Z5477,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2551 121),Z6807,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5000,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u110 Z1961 110),Z5606,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6965,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨Z1370,(R Z5144 u84 84),Z1370,Z1370⟩,⟨Z2151,Z5713,Z2151,Z2151⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7333 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4642,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5264,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6031,Z2339,Z2339⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7819 u108 108),(R u1 Z18 1)⟩,⟨Z787,Z4746,Z787,Z787⟩,⟨Z1732,Z5298,Z1732,Z1732⟩,⟨(R Z2424 u63 63),(R Z6675 u108 108),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨Z976,Z4899,Z976,Z976⟩,⟨Z1851,Z5521,Z1851,Z1851⟩,⟨Z2629,Z6856,Z2629,Z2629⟩⟩,⟨⟨Z447,Z3994,Z447,Z447⟩,⟨Z1182,(R Z5066 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z5639,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R Z7043 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z599,Z4438,Z599,Z599⟩,⟨(R Z1445 u84 84),(R Z5173 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨(R u127 Z3254 127),(R (R Z7449 u28 28) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,(R Z4766 u84 84),Z809,Z809⟩,⟨Z1761,Z5439,Z1761,Z1761⟩,⟨Z2454,(R Z6738 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z317 7),Z3782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z4926,Z1058,Z1058⟩,⟨Z1897,Z5552,Z1897,Z1897⟩,⟨(R u52 Z2668 52),Z6890,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u90 Z486 90),Z4082,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1229 u84 84),(R Z5107 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2064 120),Z5667,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2938 57),(R Z7163 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4505,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 Z1515 62),Z5220,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,⟨Z3352,(R Z7548 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z4830,Z864,Z864⟩,⟨Z1797,Z5462,Z1797,Z1797⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z4979,Z1088,Z1088⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨Z2735,Z6918,Z2735,Z2735⟩⟩,⟨⟨Z540,(R Z4170 u84 84),Z540,Z540⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5128 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z5689,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7273,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u110 Z691 110),Z4570,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5250,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2310,Z5838,Z2310,Z2310⟩,⟨Z3413,(R Z7614 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3696,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z926,Z4861,Z926,Z926⟩,⟨Z1825,Z5483,Z1825,Z1825⟩,⟨(R u52 Z2563 52),Z6813,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R u7 Z1132 7),Z5030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),Z5611,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z573,Z4338,Z573,Z573⟩,⟨Z1376,(R Z5150 u84 84),Z1376,Z1376⟩,⟨(R Z2162 u46 46),Z5723,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3059 121),Z7370,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4674,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1692 65),Z5270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6111,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3452,(R Z7714 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,(R Z4753 u84 84),Z796,Z796⟩,⟨Z1740,Z5305,Z1740,Z1740⟩,⟨Z2428,Z6715,Z2428,Z2428⟩⟩,⟨⟨(R Z296 u69 69),Z3757,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u52 Z983 52),(R Z4909 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1867 u116 116),Z5525,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2652,(R Z6865 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z462,Z4014,Z462,Z462⟩,⟨Z1196,(R Z5071 u84 84),Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5653,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,(R Z7064 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z624,Z4454,Z624,Z624⟩,⟨(R Z1469 u31 31),(R Z5179 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7489,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z4777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨Z2472,(R Z6744 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z322 71),Z3800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z4935,Z1067,Z1067⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨(R u52 Z2675 52),Z6895,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5113 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 Z2072 120),Z5673,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2945 57),(R Z7198 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z655,Z4518,Z655,Z655⟩,⟨(R u95 Z1582 95),Z5229,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2252,Z5803,Z2252,Z2252⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z895 90),Z4838,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1813,Z5467,Z1813,Z1813⟩,⟨(R u121 Z2535 121),(R Z6789 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z5596,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2744,Z6932,Z2744,Z2744⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5132 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z7293,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,Z4594,Z705,Z705⟩,⟨(R (R Z1632 u28 28) u64 64),Z5254,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u46 46),Z5848,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,(R Z7633 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3712,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z940,Z4869,Z940,Z940⟩,⟨Z1829,Z5489,Z1829,Z1829⟩,⟨Z2585,(R Z6819 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z402 1),Z3877,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5617,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z6993 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z578,Z4354,Z578,Z578⟩,⟨(R u95 Z1384 95),(R Z5155 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u110 Z2180 110),Z5736,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7392 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4702,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1700 65),Z5277,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6295,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R (R Z7755 u28 28) u108 108),(R u1 Z7 1)⟩,⟨Z774,Z4736,Z774,Z774⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨Z2401,(R Z6335 u108 108),Z2401,Z2401⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R Z966 u84 84),Z4884,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1834 52),Z5499,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6835 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3903 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5058 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),(R Z7012 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z589,Z4398,Z589,Z589⟩,⟨(R u90 Z1423 90),(R Z5163 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,(R Z4758 u84 84),Z802,Z802⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨(R u127 Z2437 127),Z6720,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3763,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z4915 u84 84),Z1044,Z1044⟩,⟨Z1874,Z5535,Z1874,Z1874⟩,⟨Z2659,(R Z6878 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u90 Z476 90),Z4031,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1208 u56 56),(R Z5096 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2052,Z5658,Z2052,Z2052⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7096,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z637,Z4482,Z637,Z637⟩,⟨(R u95 Z1484 95),Z5210,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2240 u108 108),Z5775,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3322,(R Z7497 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4809,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5450,Z1788,Z1788⟩,⟨(R u110 Z2482 110),Z6757,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u71 Z331 71),Z3808,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z4962,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1922 u69 69),Z5577,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u52 Z2686 52),Z6901,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z519,(R Z4142 u84 84),Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5119 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z5680,Z2078,Z2078⟩,⟨(R u121 Z2956 121),Z7215,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4538,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5241,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2257,Z5821,Z2257,Z2257⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z909,Z4843,Z909,Z909⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6801,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨(R u110 Z1952 110),Z5602,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6942 u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z551,Z4235,Z551,Z551⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2131,Z5709,Z2131,Z2131⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7303 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5261,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2332,Z5971,Z2332,Z2332⟩,⟨Z3439,Z7661,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7799 u108 108),(R u1 Z15 1)⟩,⟨Z780,Z4740,Z780,Z780⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨Z2408,(R Z6615 u108 108),Z2408,Z2408⟩⟩,⟨⟨Z269,Z3738,Z269,Z269⟩,⟨Z971,Z4892,Z971,Z971⟩,⟨(R u52 Z1838 52),Z5515,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2619 52),(R Z6843 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3978 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5063 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2010 71),Z5634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2855 120),(R Z7031 u108 108),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z596 u108 108),Z4426,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u90 Z1433 90),(R Z5168 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2212,Z5755,Z2212,Z2212⟩,⟨(R u62 Z3183 62),(R Z7440 u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,(R Z4762 u84 84),Z806,Z806⟩,⟨Z1758,Z5435,Z1758,Z1758⟩,⟨(R u127 Z2444 127),Z6733,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z4923,Z1053,Z1053⟩,⟨Z1894,Z5542,Z1894,Z1894⟩,⟨(R Z2663 u116 116),Z6887,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u90 Z482 90),Z4062,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u120 Z1223 120),(R Z5102 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2059 120),Z5664,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7153,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z647 u69 69),Z4490,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u62 Z1504 62),Z5215,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2245,Z5789,Z2245,Z2245⟩,⟨Z3339,(R Z7518 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),Z4826,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,Z5458,Z1792,Z1792⟩,⟨(R (R Z2505 u108 108) u128 128),Z6772,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1081,Z4972,Z1081,Z1081⟩,⟨Z1927,Z5588,Z1927,Z1927⟩,⟨Z2719,Z6905,Z2719,Z2719⟩⟩,⟨⟨Z526,(R Z4158 u84 84),Z526,Z526⟩,⟨(R u90 Z1317 90),(R Z5123 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u110 Z682 110),Z4558,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5247,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2261,Z5828,Z2261,Z2261⟩,⟨Z3388,(R Z7608 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z165,Z3691,Z165,Z165⟩,⟨Z919,Z4857,Z919,Z919⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨Z2556,(R Z6808 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5010,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1963,Z5608,Z1963,Z1963⟩,⟨(R u62 Z2777 62),(R Z6967 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z561,Z4322,Z561,Z561⟩,⟨(R u95 Z1372 95),(R Z5146 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2157 u46 46),Z5715,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7337,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4654,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1669 1),Z5266,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2347 u125 125),Z6041,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z7696 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7822,(R u65 Z19 65)⟩,⟨Z790,Z4747,Z790,Z790⟩,⟨Z1735,Z5299,Z1735,Z1735⟩,⟨(R Z2425 u63 63),(R Z6691 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z293,Z3752,Z293,Z293⟩,⟨(R u52 Z977 52),(R Z4904 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1857,Z5522,Z1857,Z1857⟩,⟨Z2632,Z6858,Z2632,Z2632⟩⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,⟨Z1184,(R Z5067 u84 84),Z1184,Z1184⟩,⟨(R u71 Z2018 71),Z5641,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7049 u108 108),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z609,Z4442,Z609,Z609⟩,⟨Z1447,(R Z5174 u84 84),Z1447,Z1447⟩,⟨Z2232,Z5761,Z2232,Z2232⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z7464 u108 108),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,Z4772,Z810,Z810⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨Z2459,Z6740,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,Z4927,Z1060,Z1060⟩,⟨Z1903,Z5557,Z1903,Z1903⟩,⟨(R u52 Z2669 52),(R Z6891 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨Z1235,(R Z5109 u84 84),Z1235,Z1235⟩,⟨(R u120 Z2068 120),Z5668,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2940 57),Z7173,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,Z4506,Z652,Z652⟩,⟨(R u62 Z1516 62),Z5222,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2249,Z5798,Z2249,Z2249⟩,⟨Z3353,(R Z7557 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z865,Z4831,Z865,Z865⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u57 Z2518 57),Z6782,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3833,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1093,Z4985,Z1093,Z1093⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨Z2740,Z6919,Z2740,Z2740⟩⟩,⟨⟨Z541,(R Z4174 u84 84),Z541,Z541⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5129 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u110 Z693 110),Z4571,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5251,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2316 u46 46),Z5839,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3415,(R Z7619 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z189,Z3707,Z189,Z189⟩,⟨Z928,Z4862,Z928,Z928⟩,⟨(R u52 Z1826 52),Z5484,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2566,(R Z6814 u108 108),Z2566,Z2566⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z5612,Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R Z6978 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z574,Z4346,Z574,Z574⟩,⟨(R u95 Z1378 95),(R Z5151 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u110 Z2167 110),Z5728,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z3060 121),(R Z7373 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6155 u108 108),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3454,(R Z7719 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,(R Z4754 u84 84),Z797,Z797⟩,⟨Z1741,Z5308,Z1741,Z1741⟩,⟨(R u127 Z2430 127),Z6716,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R Z297 u69 69),Z3758,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u52 Z986 52),(R Z4910 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5526,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R Z466 u26 26),Z4018,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1203,(R Z5090 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2023 71),Z5654,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2865 127),Z7068,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z625,Z4462,Z625,Z625⟩,⟨(R Z1470 u31 31),(R Z5181 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2236 u108 108),Z5769,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),Z4782,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z5446,Z1770,Z1770⟩,⟨(R (R Z2475 u46 46) u64 64),Z6749,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),Z4953,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1914,Z5570,Z1914,Z1914⟩,⟨(R u52 Z2676 52),Z6896,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z514,Z4103,Z514,Z514⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5115 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u120 Z2073 120),Z5674,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4526,Z657,Z657⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5230,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2253,Z5805,Z2253,Z2253⟩,⟨Z3372,Z7582,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4839,Z897,Z897⟩,⟨Z1814,Z5468,Z1814,Z1814⟩,⟨(R u121 Z2538 121),Z6793,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3840,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1102,Z4992,Z1102,Z1102⟩,⟨(R Z1948 u46 46),Z5598,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2757,Z6933,Z2757,Z2757⟩⟩,⟨⟨Z546,Z4210,Z546,Z546⟩,⟨Z1341,(R Z5133 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z7294,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4602,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1637 95),Z5256,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u110 Z2322 110),Z5853,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z4870,Z942,Z942⟩,⟨(R u52 Z1830 52),Z5492,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2596,Z6822,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5043,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6995 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z580,Z4362,Z580,Z580⟩,⟨(R u95 Z1385 95),(R Z5157 u84 84),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5738,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z7398,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5278,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6305,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3469,(R (R Z7744 u28 28) u108 108),Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36202 ok36202)
